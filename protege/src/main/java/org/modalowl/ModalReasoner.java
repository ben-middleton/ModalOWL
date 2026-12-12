package org.modalowl;

import java.io.*;
import java.util.*;
import java.util.function.Function;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.util.Version;

final class ModalReasoner extends ClassReasonerBase {
    private final NativeEngine engine = new NativeEngine();
    private Hierarchy cached;
    private ActualTypes actual;
    private Compiler compiled;
    private List<OWLClass> names;
    private Set<OWLNamedIndividual> individuals;
    private Set<OWLEntity> signature;
    private Boolean consistent;

    ModalReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    public String getReasonerName() { return "Modal OWL"; }
    public Version getReasonerVersion() { return new Version(0,5,0,0); }
    public void interrupt() { engine.interrupt(); }
    public void dispose() { interrupt(); super.dispose(); }

    private void invalidate() {
        cached = null;
        actual = null;
        compiled = null;
        names = null;
        individuals = null;
        signature = null;
        consistent = null;
    }
    public synchronized void flush() { super.flush(); invalidate(); }
    protected synchronized void handleChanges(Set<OWLAxiom> added, Set<OWLAxiom> removed) { invalidate(); }

    private void loadSignature() {
        if (names == null) {
            for (OWLOntology ontology : getRootOntology().getImportsClosure()) {
                for (OWLImportsDeclaration declaration : ontology.getImportsDeclarations())
                    if (ontology.getOWLOntologyManager().getImportedOntology(declaration) == null)
                        throw new ReasonerInternalException("Unresolved import " + declaration.getIRI());
            }
            Set<OWLClass> classes = new TreeSet<>();
            individuals = new TreeSet<>();
            signature = new HashSet<>();
            for (OWLAxiom axiom : getReasonerAxioms()) {
                classes.addAll(axiom.getClassesInSignature());
                individuals.addAll(axiom.getIndividualsInSignature());
                signature.addAll(axiom.getSignature());
            }
            classes.add(getOWLDataFactory().getOWLThing());
            classes.add(getOWLDataFactory().getOWLNothing());
            names = new ArrayList<>(classes);
        }
    }

    private Compiler prepare(Collection<OWLClassExpression> extra) {
        engine.begin();
        loadSignature();
        if (getFreshEntityPolicy() == FreshEntityPolicy.DISALLOW) for (OWLClassExpression q : extra) {
            for (OWLEntity e : q.getSignature())
                if (!e.isBuiltIn() && !e.getIRI().equals(Compiler.MODAL_ROLE) && !signature.contains(e))
                    throw new FreshEntitiesException(e);
        }
        if (compiled != null && extra.stream().allMatch(compiled::contains)) return compiled;
        Set<OWLClassExpression> terms = new LinkedHashSet<>(names);
        terms.addAll(extra);
        Compiler result = new Compiler(getReasonerAxioms(),terms);
        // Fresh terms can introduce additional rigid individuals. Keep them
        // scoped to this request instead of growing the base ontology.
        if (terms.size() == names.size()) compiled = result;
        return result;
    }

    synchronized Hierarchy hierarchy(OWLClassExpression term) {
        if (cached == null || !cached.contains(term)) {
            Compiler c = prepare(Collections.singleton(term));
            List<OWLClassExpression> terms = new ArrayList<>(names);
            if (!terms.contains(term)) terms.add(term);
            int[] ids = terms.stream().mapToInt(c::expr).toArray();
            StringBuilder request = new StringBuilder(c.program).append("classify");
            for (int id : ids) request.append(' ').append(id);
            request.append('\n');
            ReasonerProgressMonitor monitor = getReasonerConfiguration().getProgressMonitor();
            monitor.reasonerTaskStarted("Classifying Modal OWL");
            try {
                cached = engine.evaluate(request.toString(),getTimeOut(),
                    input -> new Hierarchy(terms,names,ids,input));
                consistent = !cached.le(getOWLDataFactory().getOWLThing(),getOWLDataFactory().getOWLNothing());
            } finally { monitor.reasonerTaskStopped(); }
        }
        if (!consistent) throw new InconsistentOntologyException();
        return cached;
    }

    private static boolean answer(BufferedReader reader) throws IOException {
        String line = reader.readLine();
        if ("true".equals(line)) return true;
        if ("false".equals(line)) return false;
        throw new ReasonerInternalException("Invalid native answer: " + line);
    }

    private <T> T checked(Compiler c, String queries, NativeEngine.ResultReader<T> read) {
        return engine.evaluate(c.program + "consistent\n" + queries,getTimeOut(),reader -> {
            consistent = answer(reader);
            if (!consistent) throw new InconsistentOntologyException();
            return read.read(reader);
        });
    }

    // A class assertion must never be answered from the necessary hierarchy,
    // even when the singleton and class both occur in the cached signature.
    private synchronized boolean test(Collection<? extends OWLAxiom> axioms) {
        Set<OWLClassExpression> extra = new LinkedHashSet<>();
        List<Function<Compiler,String>> pending = new ArrayList<>();
        BitSet expectFalse = new BitSet();
        OWLDataFactory df = getOWLDataFactory();
        for (OWLAxiom axiom : axioms) {
            if (axiom instanceof OWLPropertyAssertionAxiom) {
                OWLPropertyAssertionAxiom<?,?> fact = (OWLPropertyAssertionAxiom<?,?>)axiom;
                OWLClassExpression value = Compiler.value(df,fact);
                if (Compiler.negative(fact)) {
                    // An absent edge is entailed only if adding it here is impossible.
                    OWLClassExpression edge = df.getOWLObjectIntersectionOf(df.getOWLObjectOneOf(fact.getSubject()),value);
                    extra.add(edge);
                    expectFalse.set(pending.size());
                    pending.add(c -> "satisfiable " + c.expr(edge));
                    continue;
                }
                axiom = df.getOWLClassAssertionAxiom(value,fact.getSubject());
            }
            if (axiom instanceof OWLClassAssertionAxiom) {
                OWLClassAssertionAxiom fact = (OWLClassAssertionAxiom)axiom;
                OWLIndividual a = fact.getIndividual();
                OWLClassExpression type = fact.getClassExpression();
                if (actual != null && a.isNamed() && individuals.contains(a.asOWLNamedIndividual()) && actual.knows(type)) {
                    if (!actual.includes(a.asOWLNamedIndividual(),type)) return false;
                    continue;
                }
                extra.add(getOWLDataFactory().getOWLObjectOneOf(a));
                extra.add(type);
                pending.add(c -> "instance " + c.nominal(a) + " " + c.expr(type));
            } else if (axiom instanceof OWLSubClassOfAxiom) {
                OWLSubClassOfAxiom sub = (OWLSubClassOfAxiom)axiom;
                OWLClassExpression a = sub.getSubClass(), b = sub.getSuperClass();
                if (cached != null && cached.contains(a) && cached.contains(b)) {
                    if (!consistent) throw new InconsistentOntologyException();
                    if (!cached.le(a,b)) return false;
                    continue;
                }
                extra.add(a);
                extra.add(b);
                pending.add(c -> "query " + c.expr(a) + " " + c.expr(b));
            } else throw new UnsupportedEntailmentTypeException(axiom);
        }
        if (pending.isEmpty()) return true;
        Compiler c = prepare(extra);
        StringBuilder questions = new StringBuilder();
        for (Function<Compiler,String> q : pending) questions.append(q.apply(c)).append('\n');
        return checked(c,questions.toString(),reader -> {
            boolean result = true;
            for (int i = 0; i < pending.size(); i++) result &= answer(reader) != expectFalse.get(i);
            return result;
        });
    }

    public synchronized boolean isConsistent() {
        if (consistent == null) {
            Compiler c = prepare(Collections.emptySet());
            consistent = engine.evaluate(c.program + "consistent\n",getTimeOut(),ModalReasoner::answer);
        }
        return consistent;
    }

    public synchronized boolean isSatisfiable(OWLClassExpression term) {
        Compiler c = prepare(Collections.singleton(term));
        return checked(c,"satisfiable " + c.expr(term) + "\n",ModalReasoner::answer);
    }

    // Fresh individuals and expressions are scoped to the request. Reuse the
    // rows for the ontology's own signature until the reasoner is flushed.
    private ActualTypes types(OWLClassExpression term, OWLNamedIndividual subject) {
        loadSignature();
        boolean fresh = subject != null && !individuals.contains(subject);
        if (!fresh && actual != null && actual.knows(term)) return actual;
        Set<OWLNamedIndividual> subjects = fresh ? new LinkedHashSet<>(individuals) : individuals;
        Set<OWLClassExpression> extra = new LinkedHashSet<>();
        extra.add(term);
        if (fresh) {
            subjects.add(subject);
            extra.add(getOWLDataFactory().getOWLObjectOneOf(subject));
        }
        Compiler c = prepare(extra);
        StringBuilder request = new StringBuilder();
        for (OWLNamedIndividual a : subjects) request.append("types ").append(c.nominal(a)).append('\n');
        ActualTypes result = checked(c,request.toString(),in -> new ActualTypes(c,subjects,names,in));
        if (c == compiled) actual = result;
        return result;
    }

    public synchronized NodeSet<OWLClass> getTypes(OWLNamedIndividual a, boolean direct) {
        OWLClass top = getOWLDataFactory().getOWLThing();
        ActualTypes assertions = types(top,a);
        return hierarchy(top).types(assertions.types(a),direct);
    }

    public synchronized NodeSet<OWLNamedIndividual> getInstances(OWLClassExpression term, boolean direct) {
        ActualTypes assertions = types(term,null);
        Set<OWLClass> stricter = direct ? getSubClasses(term,false).getFlattened() : Collections.emptySet();
        return assertions.instances(term,stricter,getIndividualNodeSetPolicy());
    }

    public synchronized Node<OWLNamedIndividual> getSameIndividuals(OWLNamedIndividual a) {
        return types(getOWLDataFactory().getOWLThing(),a).same(a);
    }
    public synchronized void precomputeInferences(InferenceType... requests) {
        List<InferenceType> wanted = Arrays.asList(requests);
        OWLClass top = getOWLDataFactory().getOWLThing();
        if (wanted.contains(InferenceType.CLASS_HIERARCHY)) hierarchy(top);
        if (wanted.contains(InferenceType.CLASS_ASSERTIONS)) types(top,null);
    }
    public synchronized boolean isPrecomputed(InferenceType t) {
        return t == InferenceType.CLASS_HIERARCHY && cached != null
            || t == InferenceType.CLASS_ASSERTIONS && actual != null;
    }
    public Set<InferenceType> getPrecomputableInferenceTypes() {
        return EnumSet.of(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
    }
    public boolean isEntailmentCheckingSupported(AxiomType<?> t) {
        return t.equals(AxiomType.SUBCLASS_OF) || t.equals(AxiomType.CLASS_ASSERTION)
            || t.equals(AxiomType.OBJECT_PROPERTY_ASSERTION) || t.equals(AxiomType.DATA_PROPERTY_ASSERTION)
            || t.equals(AxiomType.NEGATIVE_OBJECT_PROPERTY_ASSERTION) || t.equals(AxiomType.NEGATIVE_DATA_PROPERTY_ASSERTION);
    }
    public boolean isEntailed(OWLAxiom a) { return test(Collections.singleton(a)); }
    public boolean isEntailed(Set<? extends OWLAxiom> axioms) { return axioms.isEmpty() || test(axioms); }
    public Node<OWLClass> getEquivalentClasses(OWLClassExpression c) { return hierarchy(c).equivalents(c); }
    public NodeSet<OWLClass> getSubClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,true,direct); }
    public NodeSet<OWLClass> getSuperClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,false,direct); }
    public Node<OWLClass> getTopClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLThing()); }
    public Node<OWLClass> getBottomClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLNothing()); }
    public Node<OWLClass> getUnsatisfiableClasses() { return getBottomClassNode(); }
}
