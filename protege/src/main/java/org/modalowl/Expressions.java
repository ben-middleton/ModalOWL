package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.expression.OWLEntityChecker;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterOWLSyntaxOWLObjectRendererImpl;
import org.semanticweb.owlapi.util.*;
import org.semanticweb.owlapi.util.mansyntax.ManchesterOWLSyntaxParser;

/** Shared Manchester query and editor vocabulary, including imported entities. */
final class Expressions implements OWLEntityChecker {
    private final Map<String,Set<OWLEntity>> names = new HashMap<>();
    private final OWLOntology ontology;
    private final SimpleShortFormProvider shortNames = new SimpleShortFormProvider();

    Expressions(OWLOntology o) {
        ontology = o;
        OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
        Set<OWLEntity> entities = new HashSet<>(Arrays.asList(df.getOWLThing(),df.getOWLNothing(),
            df.getOWLTopObjectProperty(),df.getOWLBottomObjectProperty(),df.getOWLBottomDataProperty(),
            df.getOWLObjectProperty(Compiler.MODAL_ROLE),df.getTopDatatype()));
        for (String[] family : Datatypes.FAMILIES)
            for (String type : family) entities.add(df.getOWLDatatype(IRI.create(type)));
        Set<OWLOntology> closure = o.getImportsClosure();
        for (OWLOntology part : closure) entities.addAll(part.getSignature());
        DefaultPrefixManager pm = new DefaultPrefixManager();
        OWLDocumentFormat f = o.getOWLOntologyManager().getOntologyFormat(o);
        if (f != null && f.isPrefixOWLOntologyFormat()) pm.copyPrefixesFrom(f.asPrefixOWLOntologyFormat());
        for (OWLEntity e : entities) {
            add(e.getIRI().toQuotedString(),e);
            add(shortNames.getShortForm(e),e);
            add(pm.getPrefixIRI(e.getIRI()),e);
            for (Map.Entry<String,String> p : pm.getPrefixName2PrefixMap().entrySet()) {
                String iri = e.getIRI().toString();
                if (iri.startsWith(p.getValue())) add(p.getKey()+iri.substring(p.getValue().length()),e);
            }
        }
    }
    private void add(String name, OWLEntity e) {
        if (name != null) names.computeIfAbsent(name,k -> new HashSet<>()).add(e);
    }
    private <T> T lookup(String name, Class<T> kind) {
        T found = null;
        for (OWLEntity e : names.getOrDefault(name,Collections.emptySet())) if (kind.isInstance(e)) {
            if (found != null) throw new IllegalArgumentException("Ambiguous name " + name + ". Use a full IRI.");
            found = kind.cast(e);
        }
        return found;
    }
    public OWLClass getOWLClass(String n) { return lookup(n,OWLClass.class); }
    public OWLObjectProperty getOWLObjectProperty(String n) { return lookup(n,OWLObjectProperty.class); }
    public OWLDataProperty getOWLDataProperty(String n) { return lookup(n,OWLDataProperty.class); }
    public OWLDatatype getOWLDatatype(String n) { return lookup(n,OWLDatatype.class); }
    public OWLNamedIndividual getOWLIndividual(String n) { return lookup(n,OWLNamedIndividual.class); }
    public OWLAnnotationProperty getOWLAnnotationProperty(String n) { return lookup(n,OWLAnnotationProperty.class); }

    OWLClassExpression parse(String text) {
        ManchesterOWLSyntaxParser parser = new org.semanticweb.owlapi.manchestersyntax.parser.ManchesterOWLSyntaxParserImpl(
            ontology.getOWLOntologyManager()::getOntologyLoaderConfiguration,ontology.getOWLOntologyManager().getOWLDataFactory());
        parser.setDefaultOntology(ontology);
        parser.setOWLEntityChecker(this);
        parser.setStringToParse(Manchester.read(text));
        return parser.parseClassExpression();
    }
    String render(OWLClassExpression c) {
        ManchesterOWLSyntaxOWLObjectRendererImpl renderer = new ManchesterOWLSyntaxOWLObjectRendererImpl();
        renderer.setShortFormProvider(new ShortFormProvider() {
            public String getShortForm(OWLEntity e) { return e.getIRI().toQuotedString(); }
            public void dispose() {}
        });
        return Manchester.write(renderer.render(c),Collections.singleton(Manchester.ROLE));
    }
}
