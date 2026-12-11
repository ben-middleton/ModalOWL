package org.modalowl;

import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.util.Version;

final class ModalReasoner extends ClassReasonerBase {
    private final NativeEngine engine = new NativeEngine();
    private Hierarchy cached;
    private Compiler compiled;
    private List<OWLClass> names;
    private Set<OWLEntity> signature;
    private Boolean consistent;

    ModalReasoner(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    public String getReasonerName() { return "Modal OWL"; }
    public Version getReasonerVersion() { return new Version(0,4,1,0); }
    public void interrupt() { engine.interrupt(); }
    public void dispose() { interrupt(); super.dispose(); }

    private void invalidate() {
        cached = null;
        compiled = null;
        names = null;
        signature = null;
        consistent = null;
    }
    public synchronized void flush() { super.flush(); invalidate(); }
    protected synchronized void handleChanges(Set<OWLAxiom> added, Set<OWLAxiom> removed) { invalidate(); }

    private Compiler prepare(Collection<OWLClassExpression> extra) {
        engine.begin();
        if (names == null) {
            for (OWLOntology ontology : getRootOntology().getImportsClosure()) {
                for (OWLImportsDeclaration declaration : ontology.getImportsDeclarations())
                    if (ontology.getOWLOntologyManager().getImportedOntology(declaration) == null)
                        throw new ReasonerInternalException("Unresolved import " + declaration.getIRI());
            }
            Set<OWLClass> classes = new TreeSet<>();
            signature = new HashSet<>();
            for (OWLAxiom axiom : getReasonerAxioms()) {
                classes.addAll(axiom.getClassesInSignature());
                signature.addAll(axiom.getSignature());
            }
            classes.add(getOWLDataFactory().getOWLThing());
            classes.add(getOWLDataFactory().getOWLNothing());
            names = new ArrayList<>(classes);
        }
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

    // Consistency and Boolean queries only need the tested left-hand sides.
    // Batch them in one native process, retaining OWLAPI's inconsistency error.
    private synchronized boolean test(Collection<? extends OWLAxiom> axioms) {
        Set<OWLClassExpression> extra = new LinkedHashSet<>();
        List<OWLSubClassOfAxiom> pending = new ArrayList<>();
        for (OWLAxiom axiom : axioms) {
            if (!(axiom instanceof OWLSubClassOfAxiom)) throw new UnsupportedEntailmentTypeException(axiom);
            OWLSubClassOfAxiom sub = (OWLSubClassOfAxiom)axiom;
            OWLClassExpression a = sub.getSubClass(), b = sub.getSuperClass();
            if (cached != null && cached.contains(a) && cached.contains(b)) {
                if (!consistent) throw new InconsistentOntologyException();
                if (!cached.le(a,b)) return false;
            } else {
                extra.add(a);
                extra.add(b);
                pending.add(sub);
            }
        }
        if (pending.isEmpty() && consistent != null) return consistent;
        Compiler c = prepare(extra);
        StringBuilder request = new StringBuilder(c.program).append("query 0 1\n");
        for (OWLSubClassOfAxiom sub : pending)
            request.append("query ").append(c.expr(sub.getSubClass())).append(' ')
                .append(c.expr(sub.getSuperClass())).append('\n');
        boolean[] answers = engine.evaluate(request.toString(),getTimeOut(),reader -> {
            boolean[] result = new boolean[pending.size()+1];
            for (int i = 0; i < result.length; i++) result[i] = answer(reader);
            return result;
        });
        consistent = !answers[0];
        if (!consistent && !axioms.isEmpty()) throw new InconsistentOntologyException();
        for (int i = 1; i < answers.length; i++) if (!answers[i]) return false;
        return consistent;
    }

    public boolean isConsistent() { return test(Collections.emptySet()); }
    public boolean isSatisfiable(OWLClassExpression c) {
        return !isEntailed(getOWLDataFactory().getOWLSubClassOfAxiom(c,getOWLDataFactory().getOWLNothing()));
    }
    public void precomputeInferences(InferenceType... types) {
        if (Arrays.asList(types).contains(InferenceType.CLASS_HIERARCHY)) hierarchy(getOWLDataFactory().getOWLThing());
    }
    public synchronized boolean isPrecomputed(InferenceType t) { return t == InferenceType.CLASS_HIERARCHY && cached != null; }
    public Set<InferenceType> getPrecomputableInferenceTypes() { return Collections.singleton(InferenceType.CLASS_HIERARCHY); }
    public boolean isEntailmentCheckingSupported(AxiomType<?> t) { return t.equals(AxiomType.SUBCLASS_OF); }
    public boolean isEntailed(OWLAxiom a) { return test(Collections.singleton(a)); }
    public boolean isEntailed(Set<? extends OWLAxiom> axioms) { return axioms.isEmpty() || test(axioms); }
    public Node<OWLClass> getEquivalentClasses(OWLClassExpression c) { return hierarchy(c).equivalents(c); }
    public NodeSet<OWLClass> getSubClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,true,direct); }
    public NodeSet<OWLClass> getSuperClasses(OWLClassExpression c, boolean direct) { return hierarchy(c).relatives(c,false,direct); }
    public Node<OWLClass> getTopClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLThing()); }
    public Node<OWLClass> getBottomClassNode() { return getEquivalentClasses(getOWLDataFactory().getOWLNothing()); }
    public Node<OWLClass> getUnsatisfiableClasses() { return getBottomClassNode(); }
}
