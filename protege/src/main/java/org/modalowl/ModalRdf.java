package org.modalowl;

import java.io.*;
import java.util.*;
import org.eclipse.rdf4j.model.*;
import org.eclipse.rdf4j.model.impl.*;
import org.eclipse.rdf4j.rio.*;
import org.eclipse.rdf4j.rio.helpers.StatementCollector;
import org.eclipse.rdf4j.rio.helpers.XMLParserSettings;
import org.eclipse.rdf4j.rio.rdfxml.*;
import org.eclipse.rdf4j.rio.turtle.*;
import org.semanticweb.owlapi.model.OWLRuntimeException;

final class ModalRdf {
    private static final ValueFactory VF = SimpleValueFactory.getInstance();
    private static final IRI POSSIBLE = owl("possibilityOf"), ON = owl("onProperty"),
        SOME = owl("someValuesFrom"), CLASS = owl("Class"), RESTRICTION = owl("Restriction"),
        ROLE = VF.createIRI(Compiler.MODAL_ROLE.toString()), TYPE = VF.createIRI(Datatypes.RDF + "type");
    private static final List<IRI> OTHER_CONSTRUCTORS = Arrays.asList(ON, SOME, owl("allValuesFrom"),
        owl("complementOf"), owl("intersectionOf"), owl("unionOf"), owl("oneOf"), owl("hasSelf"), owl("hasValue"));
    private static IRI owl(String s) { return VF.createIRI(Datatypes.OWL + s); }
    final Model graph = new LinkedHashModel();
    final Map<String,String> prefixes = new LinkedHashMap<>();

    RDFParser parser(boolean xml) {
        RDFParser parser = xml ? new RDFXMLParser() : new TurtleParser();
        parser.setRDFHandler(new StatementCollector(graph,prefixes));
        if (xml) {
            parser.set(XMLParserSettings.LOAD_EXTERNAL_DTD,false);
            parser.set(XMLParserSettings.EXTERNAL_GENERAL_ENTITIES,false);
            parser.set(XMLParserSettings.EXTERNAL_PARAMETER_ENTITIES,false);
        }
        return parser;
    }

    boolean decode() {
        List<Statement> terms = new ArrayList<>(graph.filter(null,POSSIBLE,null));
        if (terms.isEmpty()) return false;
        if (graph.contains(null,ON,ROLE))
            throw new OWLRuntimeException("Reserved Modal OWL implementation property in input");
        for (Statement t : terms) {
            Resource node = t.getSubject();
            int count = graph.filter(node,POSSIBLE,null).size();
            if (count != 1)
                throw new OWLRuntimeException("owl:possibilityOf requires exactly one operand. Found " + count
                    + ".\nSuggestion: Use a separate anonymous class for each possibility.");
            if (!(node instanceof BNode) || !(t.getObject() instanceof Resource)
                || graph.contains(node,TYPE,RESTRICTION)
                || OTHER_CONSTRUCTORS.stream().anyMatch(p -> graph.contains(node,p,null)))
                throw new OWLRuntimeException("owl:possibilityOf requires an anonymous class with one class operand."
                    + "\nSuggestion: Use a blank node with no other class constructor, as in [ owl:possibilityOf :Storm ].");
            graph.remove(t);
            graph.remove(node,TYPE,CLASS);
            graph.add(node,TYPE,RESTRICTION);
            graph.add(node,ON,ROLE);
            graph.add(node,SOME,t.getObject());
        }
        graph.add(ROLE,TYPE,owl("ObjectProperty"));
        return true;
    }

    void encode() {
        for (Statement t : new ArrayList<>(graph.filter(null,ON,ROLE))) {
            Resource node = t.getSubject();
            Set<Value> fillers = graph.filter(node,SOME,null).objects();
            if (fillers.size() != 1) throw new OWLRuntimeException("Malformed internal possibility: " + node);
            Value operand = fillers.iterator().next();
            graph.remove(node,SOME,operand);
            graph.remove(t);
            graph.remove(node,TYPE,RESTRICTION);
            graph.add(node,TYPE,CLASS);
            graph.add(node,POSSIBLE,operand);
        }
        graph.remove(ROLE,TYPE,owl("ObjectProperty"));
    }

    void write(Writer writer, boolean xml) {
        RDFWriter out = xml ? new RDFXMLWriter(writer) : new TurtleWriter(writer);
        out.startRDF();
        prefixes.forEach(out::handleNamespace);
        graph.forEach(out::handleStatement);
        out.endRDF();
    }
}
