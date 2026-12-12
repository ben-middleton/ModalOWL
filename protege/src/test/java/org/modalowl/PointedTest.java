package org.modalowl;

import static org.modalowl.IntegrationTest.*;
import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

final class PointedTest {
    static void run() throws Exception {
        for (String file : List.of("examples/actual.ttl","examples/actual.omn")) {
            OWLOntologyManager m = manager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(file));
            Expressions language = new Expressions(o);
            OWLNamedIndividual p = language.getOWLIndividual("p");
            OWLClass child = language.getOWLClass("Child"), adult = language.getOWLClass("Adult");
            OWLClassExpression one = df.getOWLObjectOneOf(p);
            OWLAxiom actual = df.getOWLClassAssertionAxiom(child,p);
            OWLAxiom necessary = df.getOWLSubClassOfAxiom(one,child);
            OWLAxiom possibleAdult = df.getOWLClassAssertionAxiom(possible(adult),p);
            OWLReasoner r = new ReasonerInfo.Factory().createReasoner(o);
            try {
                require(r.isEntailmentCheckingSupported(AxiomType.CLASS_ASSERTION),"instance checking advertised");
                require(o.containsAxiom(actual) && r.isConsistent(),"actual Child at the point in " + file);
                require(r.isEntailed(actual) && !r.isEntailed(necessary),"actual and necessary membership");
                require(!r.isEntailed(df.getOWLClassAssertionAxiom(adult,p)),"a possible adult only");
                require(r.isEntailed(Set.of(actual,possibleAdult,df.getOWLSubClassOfAxiom(child,possible(adult)))),
                    "mixed Boolean queries");
                require(!r.isEntailed(Set.of(actual,necessary)),"mixed negative answer");
                require(!r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"Boolean instance test classified everything");
                r.precomputeInferences(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
                require(r.isPrecomputed(InferenceType.CLASS_ASSERTIONS),"materialized actual assertions");
                require(!r.getSuperClasses(one,false).containsEntity(child),"singleton inclusion in hierarchy");
                require(r.isEntailed(actual) && !r.isEntailed(necessary),"cached singleton did not override assertion");
                require(r.getTypes(p,true).getFlattened().equals(Set.of(child)),"direct type");
                require(r.getInstances(possible(adult),false).containsEntity(p),"query-only modal expression");
                require(!r.getInstances(possible(adult),true).containsEntity(p),"more specific direct type");
                require(r.getInstances(child,true).containsEntity(p),"direct instance");
                require(!r.getInstances(adult,false).containsEntity(p),"separate actual extension");
                m.addAxiom(o,necessary);
                require(r.isConsistent(),"pending edit");
                r.flush();
                require(!r.isPrecomputed(InferenceType.CLASS_ASSERTIONS) && !r.isConsistent(),"necessary assertion clashes");
                try { r.getTypes(p,false); throw new AssertionError("inconsistent types returned"); }
                catch (InconsistentOntologyException expected) { /* OWLAPI contract */ }
                m.removeAxiom(o,necessary);
                m.removeAxiom(o,actual);
                r.flush();
                require(r.isConsistent() && !r.isEntailed(actual) && !r.getInstances(child,false).containsEntity(p),
                    "removed actual assertion");
            } finally { r.dispose(); }

            // Preserve the distinction through serialization, including a
            // singleton on the left of a general subclass axiom.
            OWLNamedIndividual q = df.getOWLNamedIndividual(IRI.create("https://example.org/actual#q"));
            OWLAnnotation note = df.getOWLAnnotation(df.getRDFSComment(),df.getOWLLiteral("necessary at every successor"));
            m.addAxioms(o,Set.of(actual,possibleAdult,df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(q),adult),
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(q),possible(adult),Set.of(note))));
            for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                    new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
                StringDocumentTarget out = new StringDocumentTarget();
                m.saveOntology(o,format,out);
                OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
                require(copy.getLogicalAxioms().equals(o.getLogicalAxioms()),
                    "instance/subclass round trip " + format + "\n" + out + "\n" + copy.getLogicalAxioms());
            }
        }
        satisfiability();
        aliases();
        propertyAssertions();
        propertyDocuments();
        ordinaryManchester();
        importClosure();
    }

    private static void propertyAssertions() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a"));
        OWLNamedIndividual b = df.getOWLNamedIndividual(IRI.create(BASE+"b"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        OWLDataProperty d = df.getOWLDataProperty(IRI.create(BASE+"d"));
        OWLLiteral value = df.getOWLLiteral(7);
        OWLClassExpression objectType = df.getOWLObjectHasValue(r,b);
        OWLClassExpression dataType = df.getOWLDataHasValue(d,value);
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        Set<OWLAxiom> facts = Set.of(df.getOWLClassAssertionAxiom(objectType,a),df.getOWLClassAssertionAxiom(dataType,a));
        Set<OWLAxiom> laws = Set.of(df.getOWLSubClassOfAxiom(one,objectType),df.getOWLSubClassOfAxiom(one,dataType));
        m.addAxioms(o,facts);
        OWLReasoner reasoner = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(reasoner.isEntailed(facts),"actual has-value class expressions");
            for (OWLAxiom law : laws) require(!reasoner.isEntailed(law),"has-value promoted to necessary membership");
            require(reasoner.getInstances(objectType,false).containsEntity(a),"actual value restriction instance");
            m.removeAxioms(o,facts);
            Set<OWLAxiom> positive = Set.of(df.getOWLObjectPropertyAssertionAxiom(r,a,b),
                df.getOWLDataPropertyAssertionAxiom(d,a,value));
            Set<OWLAxiom> negative = Set.of(df.getOWLNegativeObjectPropertyAssertionAxiom(r,a,b),
                df.getOWLNegativeDataPropertyAssertionAxiom(d,a,value));
            for (OWLAxiom fact : negative) require(!reasoner.isEntailed(fact),"missing value is unknown");
            m.addAxioms(o,positive);
            require(reasoner.isEntailed(positive) && reasoner.isEntailed(facts),"property assertions give actual values");
            for (OWLAxiom law : laws) require(!reasoner.isEntailed(law),"property assertion promoted to a law");
            for (OWLAxiom fact : negative) {
                require(!reasoner.isEntailed(fact),"positive edge excluded");
                m.addAxiom(o,fact);
                require(!reasoner.isConsistent(),"opposite assertions clash at the point");
                m.removeAxiom(o,fact);
            }
            m.removeAxioms(o,positive);
            m.addAxioms(o,negative);
            for (OWLClassExpression type : List.of(objectType,dataType)) {
                OWLClassExpression edge = df.getOWLObjectIntersectionOf(one,type);
                require(!reasoner.isSatisfiable(edge),"denied value at the point");
                require(!reasoner.isEntailed(df.getOWLSubClassOfAxiom(edge,df.getOWLNothing())),
                    "denial promoted to a law");
            }
            OWLAxiom future = df.getOWLClassAssertionAxiom(possible(df.getOWLObjectIntersectionOf(objectType,dataType)),a);
            OWLAxiom other = df.getOWLObjectPropertyAssertionAxiom(r,b,b);
            m.addAxioms(o,Set.of(future,other,df.getOWLNegativeDataPropertyAssertionAxiom(d,b,value)));
            require(reasoner.isConsistent(),"denied edges can hold at a successor and on other subjects");
            require(reasoner.isEntailed(negative),"actual negative assertions");
            for (OWLAxiom fact : negative)
                require(reasoner.isEntailmentCheckingSupported(fact.getAxiomType())
                    && reasoner.isEntailed(Set.of(fact,future,other)),"mixed assertion query");
            for (OWLAxiom fact : positive)
                require(reasoner.isEntailmentCheckingSupported(fact.getAxiomType())
                    && !reasoner.isEntailed(fact),"possible edge is not actual");
            m.addAxiom(o,df.getOWLSameIndividualAxiom(a,b));
            require(!reasoner.isConsistent(),"denial applies to aliases");
        } finally { reasoner.dispose(); }
    }

    private static void propertyDocuments() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/properties.omn"));
        Set<OWLAxiom> facts = new HashSet<>();
        for (OWLAxiom axiom : o.getLogicalAxioms())
            if (axiom instanceof OWLPropertyAssertionAxiom) facts.add(axiom);
        require(facts.size() == 4,"all four property facts parsed");
        for (OWLDocumentFormat format : List.of(new ManchesterSyntaxDocumentFormat(),
                new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
            StringDocumentTarget out = new StringDocumentTarget();
            m.saveOntology(o,format,out);
            OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
            require(copy.getLogicalAxioms().equals(o.getLogicalAxioms()),"property round trip " + format);
            OWLReasoner r = new ReasonerInfo.Factory().createReasoner(copy);
            try {
                r.precomputeInferences(InferenceType.CLASS_HIERARCHY,InferenceType.CLASS_ASSERTIONS);
                require(r.isConsistent() && r.isEntailed(facts),"actual property facts in " + format);
                Expressions e = new Expressions(copy);
                require(!r.isEntailed(df.getOWLSubClassOfAxiom(e.parse("{train}"),e.parse("at value north"))),
                    "the train can leave North in " + format);
            } finally { r.dispose(); }
        }
    }

    private static void ordinaryManchester() throws Exception {
        // Even a document containing no possibility can mix necessary and
        // actual memberships, including assertions with compound targets.
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology(IRI.create("https://example.org/weather"));
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a"));
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLAxiom actual = df.getOWLClassAssertionAxiom(cls("Actual"),a);
        OWLAxiom necessary = df.getOWLSubClassOfAxiom(one,cls("Necessary"));
        OWLAxiom compound = df.getOWLSubClassOfAxiom(one,df.getOWLObjectIntersectionOf(cls("A"),cls("B")));
        m.addAxioms(o,Set.of(actual,necessary,compound));
        ManchesterSyntaxDocumentFormat format = new ManchesterSyntaxDocumentFormat();
        format.setDefaultPrefix(BASE);
        StringDocumentTarget out = new StringDocumentTarget();
        m.saveOntology(o,format,out);
        OWLOntology copy = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(out.toString()));
        require(copy.getLogicalAxioms().equals(o.getLogicalAxioms()),"non-modal Manchester assertions\n" + out);
        OWLReasoner reasoner = new ReasonerInfo.Factory().createReasoner(copy);
        try {
            require(reasoner.isEntailed(Set.of(actual,necessary,compound)),"non-modal entailments");
            require(!reasoner.isEntailed(df.getOWLSubClassOfAxiom(one,cls("Actual"))),"actual-only non-modal fact");
            require(reasoner.isEntailed(df.getOWLClassAssertionAxiom(cls("Necessary"),a)),"reflexivity");
        } finally { reasoner.dispose(); }
    }

    private static void satisfiability() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a"));
        OWLClass p = cls("P"), q = cls("Q");
        OWLClassExpression one = df.getOWLObjectOneOf(a);
        OWLClassExpression guard = df.getOWLObjectSomeValuesFrom(df.getOWLTopObjectProperty(),
            df.getOWLObjectIntersectionOf(one,p));
        m.addAxioms(o,Set.of(df.getOWLClassAssertionAxiom(p,a),df.getOWLSubClassOfAxiom(guard,one),
            df.getOWLDisjointClassesAxiom(one,q)));
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(!r.isSatisfiable(q),"actual point is a singleton");
            require(!r.isEntailed(df.getOWLSubClassOfAxiom(q,df.getOWLNothing())),"successor may add another object");
            require(!r.getBottomClassNode().contains(q),"necessary bottom equivalence");
            m.removeAxiom(o,df.getOWLClassAssertionAxiom(p,a));
            m.removeAxiom(o,df.getOWLDisjointClassesAxiom(one,q));
            require(r.isSatisfiable(q),"satisfiable after non-buffered edit");
            require(!r.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(one,q),df.getOWLNothing())),
                "without the actual premise a can be Q");
            m.addAxioms(o,Set.of(df.getOWLClassAssertionAxiom(p,a),df.getOWLSubClassOfAxiom(
                df.getOWLObjectIntersectionOf(p,possible(q)),df.getOWLNothing())));
            require(r.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLObjectIntersectionOf(one,q),df.getOWLNothing())),
                "actual premise affects necessary entailment");
        } finally { r.dispose(); }
    }

    private static void aliases() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a")), b = df.getOWLNamedIndividual(IRI.create(BASE+"b"));
        OWLClass p = cls("P"), alias = cls("Alias"), parent = cls("Parent");
        m.addAxioms(o,Set.of(df.getOWLClassAssertionAxiom(p,a),df.getOWLClassAssertionAxiom(df.getOWLObjectOneOf(b),a),
            df.getOWLEquivalentClassesAxiom(p,alias),df.getOWLSubClassOfAxiom(alias,parent)));
        for (IndividualNodeSetPolicy policy : IndividualNodeSetPolicy.values()) {
            SimpleConfiguration config = new SimpleConfiguration(new NullReasonerProgressMonitor(),
                FreshEntityPolicy.ALLOW,Long.MAX_VALUE,policy);
            OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o,config);
            try {
                require(r.getTypes(b,true).getFlattened().equals(Set.of(p,alias)),"equivalent direct types");
                require(r.getTypes(b,false).containsEntity(parent),"inherited type");
                require(r.getSameIndividuals(a).getEntities().equals(Set.of(a,b)),"rigid identity");
                require(r.getInstances(p,true).getNodes().size() == (policy == IndividualNodeSetPolicy.BY_NAME ? 2 : 1),
                    "individual grouping " + policy);
                require(r.getInstances(parent,true).isEmpty(),"indirect only");
                OWLNamedIndividual fresh = df.getOWLNamedIndividual(IRI.create(BASE+"fresh"));
                require(r.getTypes(fresh,true).getFlattened().equals(Set.of(df.getOWLThing())),"fresh subject");
                require(!r.getInstances(df.getOWLThing(),false).containsEntity(fresh),"fresh subject leaked");
            } finally { r.dispose(); }
        }
    }

    private static void importClosure() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology imported = m.loadOntologyFromOntologyDocument(new File("examples/actual.ttl"));
        OWLOntology root = m.createOntology();
        m.applyChange(new AddImport(root,df.getOWLImportsDeclaration(IRI.create("https://example.org/actual"))));
        Expressions e = new Expressions(imported);
        OWLNamedIndividual p = e.getOWLIndividual("p");
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(root);
        try {
            require(r.isConsistent() && r.getInstances(e.getOWLClass("Child"),false).containsEntity(p),
                "actual assertion in import");
            m.addAxiom(root,df.getOWLClassAssertionAxiom(e.getOWLClass("Adult"),p));
            require(!r.isConsistent(),"imports and local assertions share one point");
        } finally { r.dispose(); }
    }
}
