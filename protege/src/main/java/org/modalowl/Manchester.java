package org.modalowl;

import java.io.StringWriter;
import java.util.*;
import java.util.regex.*;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterOWLSyntaxObjectRenderer;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterOWLSyntaxPrefixNameShortFormProvider;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.ShortFormProvider;

/** Rewrite only complete Manchester tokens. Quoted names, IRIs, comments and
 * annotation strings retain their original spelling, escapes and whitespace. */
final class Manchester {
    private static final Pattern TOKENS = Pattern.compile(
        "#[^\r\n]*|<[^>]*>|\"(?:\\\\.|[^\"\\\\])*\"|'(?:\\\\.|[^'\\\\])*'|[^\\s(){}\\[\\],<>\"'#]+|\\S");
    static final String ROLE = "<" + Compiler.MODAL_ROLE + ">";

    // The OWLAPI 4 Manchester writer skips every anonymous subclass. Use its
    // SuperClassOf section when possible. When both sides are anonymous the
    // frame header itself must contain a class expression.
    static String generalInclusions(OWLOntology o, OWLDocumentFormat format) {
        ShortFormProvider names = new ManchesterOWLSyntaxPrefixNameShortFormProvider(format);
        StringBuilder out = new StringBuilder();
        for (OWLSubClassOfAxiom ax : new TreeSet<>(o.getAxioms(AxiomType.SUBCLASS_OF))) {
            if (!ax.getSubClass().isAnonymous()) continue;
            boolean reverse = !ax.getSuperClass().isAnonymous();
            String left = render(ax.getSubClass(),names);
            String right = render(ax.getSuperClass(),names);
            if (!(ax.getSubClass() instanceof OWLObjectOneOf)) left = "(" + left + ")";
            out.append("\nClass: ").append(reverse ? right : left)
                .append(reverse ? "\n    SuperClassOf: " : "\n    SubClassOf: ");
            if (ax.isAnnotated()) {
                StringJoiner annotations = new StringJoiner(", ","Annotations: ","\n        ");
                for (OWLAnnotation annotation : ax.getAnnotations()) annotations.add(render(annotation,names));
                out.append(annotations);
            }
            out.append(reverse ? left : right).append('\n');
        }
        return out.toString();
    }

    // Let the stock reader resolve prefixes, individuals, annotations and
    // fillers. A temporary equivalence carries the anonymous frame subject
    // through parsing. It never becomes part of the returned ontology.
    static String expandHeaders(String text, List<IRI> headers) {
        Matcher tokens = TOKENS.matcher(text);
        StringBuilder out = new StringBuilder();
        int pos = 0;
        boolean header = false;
        while (tokens.find()) {
            String token = tokens.group();
            if (token.startsWith("#")) continue;
            if (header && (token.equals("{") || token.equals("("))) {
                IRI id = IRI.create("urn:uuid:" + UUID.randomUUID());
                headers.add(id);
                out.append(text,pos,tokens.start()).append(id.toQuotedString()).append("\n    EquivalentTo: ");
                pos = tokens.start();
            }
            header = token.equalsIgnoreCase("Class:");
        }
        return headers.isEmpty() ? text : out.append(text,pos,text.length()).toString();
    }

    static void restoreHeaders(OWLOntology o, List<IRI> headers) {
        OWLOntologyManager m = o.getOWLOntologyManager();
        OWLDataFactory df = m.getOWLDataFactory();
        for (IRI id : headers) {
            OWLClass temp = df.getOWLClass(id);
            Set<OWLEquivalentClassesAxiom> defs = o.getEquivalentClassesAxioms(temp);
            Set<OWLSubClassOfAxiom> axioms = o.getSubClassAxiomsForSubClass(temp);
            Set<OWLAxiom> remove = new HashSet<>(o.getDeclarationAxioms(temp));
            remove.addAll(defs);
            remove.addAll(axioms);
            if (defs.size() != 1 || axioms.isEmpty() || !remove.containsAll(o.getReferencingAxioms(temp)))
                throw new OWLRuntimeException("An anonymous class frame requires a SubClassOf section.");
            OWLClassExpression lhs = defs.iterator().next().getClassExpressionsMinus(temp).iterator().next();
            m.removeAxioms(o,remove);
            for (OWLSubClassOfAxiom ax : axioms)
                m.addAxiom(o,df.getOWLSubClassOfAxiom(lhs,ax.getSuperClass(),ax.getAnnotations()));
        }
    }

    /** Keep the private encoding out of both editor text and profile diagnostics. */
    static String render(OWLObject object, ShortFormProvider names) {
        StringWriter out = new StringWriter();
        object.accept(new ManchesterOWLSyntaxObjectRenderer(out,names) {
            @Override public void visit(OWLObjectSomeValuesFrom e) {
                OWLObjectPropertyExpression p = e.getProperty();
                if (p.isAnonymous() || !p.asOWLObjectProperty().getIRI().equals(Compiler.MODAL_ROLE)) {
                    super.visit(e);
                    return;
                }
                write("possible ");
                OWLClassExpression operand = e.getFiller();
                if (operand.isAnonymous()) write('(');
                operand.accept(this);
                if (operand.isAnonymous()) write(')');
            }
            @Override public void visit(OWLObjectComplementOf e) {
                if (e.getOperand().isAnonymous()) { super.visit(e); return; }
                write("not ");
                e.getOperand().accept(this);
            }
        });
        return out.toString().trim();
    }

    /** Offsets produced by OWLAPI refer to the expanded restriction. Map them
     * back to the text a user typed for error highlighting in the native editor. */
    static final class Translation {
        final String text;
        private final List<Edit> edits;
        Translation(String text, List<Edit> edits) { this.text = text; this.edits = edits; }
        boolean changed() { return !edits.isEmpty(); }
        int sourceOffset(int offset) {
            int shift = 0;
            for (Edit e : edits) {
                if (offset < e.start) break;
                if (offset < e.end) return e.originalStart;
                shift = e.end - e.originalEnd;
            }
            return Math.min(text.length(),Math.max(0,offset)) - shift;
        }
    }
    private static final class Edit {
        final int start, end, originalStart, originalEnd;
        Edit(int start, int end, int originalStart, int originalEnd) {
            this.start = start; this.end = end;
            this.originalStart = originalStart; this.originalEnd = originalEnd;
        }
    }

    static String read(String text) { return translate(text).text; }

    static Translation translate(String text) {
        if (!text.contains("possible")) return new Translation(text,Collections.emptyList());
        List<String> words = new ArrayList<>();
        List<Integer> starts = new ArrayList<>(), stops = new ArrayList<>();
        Matcher tokens = TOKENS.matcher(text);
        while (tokens.find()) {
            if (tokens.group().startsWith("#")) continue;
            words.add(tokens.group());
            starts.add(tokens.start());
            stops.add(tokens.end());
        }
        int n = words.size();
        int[] end = new int[n], closing = new int[n];
        Deque<Integer> brackets = new ArrayDeque<>();
        // Compute the extent of one unary operand. OWLAPI requires parentheses
        // around a restriction used as another restriction's filler.
        for (int i = n-1; i >= 0; i--) {
            String w = words.get(i);
            end[i] = i;
            if (w.equals(")") || w.equals("}")) brackets.push(i);
            else if (w.equals("(") || w.equals("{")) {
                if (!brackets.isEmpty()) end[i] = brackets.pop();
            } else if (w.equals("possible")) {
                if (i+1 == n) throw new IllegalArgumentException("Missing operand after possible");
                end[i] = end[i+1];
                closing[end[i]]++;
            } else if (i+2 < n && Arrays.asList("some","value","only").contains(words.get(i+1))) {
                end[i] = end[i+2];
            } else if (i+1 < n && words.get(i+1).equalsIgnoreCase("Self")) {
                end[i] = i+1;
            } else if (i+1 < n && (words.get(i+1).startsWith("@") || words.get(i+1).startsWith("^^"))) {
                end[i] = i+1;
                if (words.get(i+1).equals("^^") && i+2 < n) end[i]++;
            }
        }
        List<Edit> edits = new ArrayList<>();
        StringBuilder out = new StringBuilder();
        int pos = 0;
        for (int i = 0; i < n; i++) {
            out.append(text,pos,starts.get(i));
            if (words.get(i).equals("possible")) {
                int start = out.length();
                out.append("(" + ROLE + " some (");
                edits.add(new Edit(start,out.length(),starts.get(i),stops.get(i)));
            } else out.append(words.get(i));
            if (closing[i] > 0) {
                int start = out.length();
                for (int j = 0; j < closing[i]; j++) out.append("))");
                edits.add(new Edit(start,out.length(),stops.get(i),stops.get(i)));
            }
            pos = stops.get(i);
        }
        return new Translation(out.append(text,pos,text.length()).toString(),edits);
    }

    static String write(String text, Set<String> roleNames) {
        Matcher m = TOKENS.matcher(text);
        List<int[]> spans = new ArrayList<>();
        List<String> tokens = new ArrayList<>();
        while (m.find()) {
            spans.add(new int[]{m.start(),m.end()});
            tokens.add(m.group());
        }
        StringBuilder out = new StringBuilder();
        int pos = 0;
        for (int i = 0; i < tokens.size(); i++) {
            if (!roleNames.contains(tokens.get(i))) continue;
            if (i > 0 && tokens.get(i-1).equals("ObjectProperty:")) {
                out.append(text,pos,spans.get(i-1)[0]);
                pos = spans.get(i)[1];
            } else if (i+1 < tokens.size() && tokens.get(i+1).equals("some")) {
                out.append(text,pos,spans.get(i)[0]).append("possible");
                pos = spans.get(++i)[1];
            }
        }
        return out.append(text,pos,text.length()).toString();
    }
}
