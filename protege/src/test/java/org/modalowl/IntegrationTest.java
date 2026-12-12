package org.modalowl;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import org.semanticweb.owlapi.formats.*;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.util.SimpleIRIMapper;

public final class IntegrationTest {
    static final OWLDataFactory df = OWLManager.getOWLDataFactory();
    static final String BASE = "https://example.org/weather#";
    static OWLOntologyManager manager() {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        ModalFormats.install(m);
        return m;
    }
    static OWLClass cls(String name) { return df.getOWLClass(IRI.create(BASE + name)); }
    static OWLClassExpression possible(OWLClassExpression c) {
        return df.getOWLObjectSomeValuesFrom(df.getOWLObjectProperty(Compiler.MODAL_ROLE),c);
    }
    static void require(boolean ok, String message) { if (!ok) throw new AssertionError(message); }

    static void roundTrips() throws Exception {
        for (String file : Arrays.asList("examples/weather.omn","examples/weather.ttl")) {
            OWLOntologyManager m = manager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(file));
            require(m.getOntologyFormat(o) instanceof ModalFormats.Format,"Modal parser selected for " + file);
            Expressions exp = new Expressions(o);
            require(exp.parse("possible possible Storm").equals(possible(possible(cls("Storm")))),"nested unary syntax");
            OWLClassExpression e = exp.parse("possible (WeatherEvent and possible Storm)");
            require(exp.parse(exp.render(e)).equals(e),"editor round trip");
            require(exp.parse("possible Storm and WeatherEvent").equals(df.getOWLObjectIntersectionOf(possible(cls("Storm")),cls("WeatherEvent"))),"unary precedence");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Outlook"),e));
            m.addAxiom(o,df.getOWLAnnotationAssertionAxiom(df.getRDFSLabel(),cls("Outlook").getIRI(),df.getOWLLiteral("possible Storm")));
            for (OWLDocumentFormat format : Arrays.asList(new ModalFormats.Format(ModalFormats.Kind.TURTLE),
                    new ManchesterSyntaxDocumentFormat(),new RDFXMLDocumentFormat(),new TurtleDocumentFormat())) {
                boolean manchester = format instanceof ManchesterSyntaxDocumentFormat;
                StringDocumentTarget out = new StringDocumentTarget();
                m.saveOntology(o,format,out);
                String text = out.toString();
                require(text.contains(manchester ? "possible" : "possibilityOf"),"missing operator: "+text);
                require(!text.contains("ModalOWLPossibilityMarker"),"private property leaked: "+text);
                OWLOntology again = manager().loadOntologyFromOntologyDocument(new StringDocumentSource(text));
                require(again.getLogicalAxioms().equals(o.getLogicalAxioms()),"logical round trip: "+format+"\n"+text+"\n"+again.getLogicalAxioms());
                require(again.containsAxiom(df.getOWLAnnotationAssertionAxiom(df.getRDFSLabel(),cls("Outlook").getIRI(),df.getOWLLiteral("possible Storm"))),"literal changed");
            }
        }
    }

    static void hierarchyAndChanges() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File("examples/weather.ttl"));
        OWLReasoner r = new ReasonerInfo.Factory().createReasoner(o);
        OWLClass forecastedStorm = cls("ForecastedStorm"), weatherEvent = cls("WeatherEvent");
        OWLClass possibleWeatherEvent = cls("PossibleWeatherEvent");
        OWLAxiom now = df.getOWLSubClassOfAxiom(forecastedStorm,weatherEvent);
        try {
            require(r.isConsistent() && !r.isEntailed(now),"a forecasted storm need not be an actual weather event");
            require(!r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"Boolean query computed a full hierarchy");
            require(r.isEntailed(Set.of(df.getOWLSubClassOfAxiom(forecastedStorm,possible(weatherEvent)),
                df.getOWLSubClassOfAxiom(forecastedStorm,possibleWeatherEvent))),"batched modal entailment");
            require(r.getSuperClasses(forecastedStorm,true).containsEntity(possibleWeatherEvent),"direct superclass");
            require(r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"hierarchy was not cached");
            require(!r.getSuperClasses(forecastedStorm,true).containsEntity(df.getOWLThing()),"transitive reduction");
            require(r.getSubClasses(possibleWeatherEvent,true).containsEntity(forecastedStorm),"direct subclass");
            m.addAxiom(o,now);
            require(!r.isEntailed(now),"buffered edits");
            r.flush();
            require(!r.isPrecomputed(InferenceType.CLASS_HIERARCHY),"stale hierarchy after flush");
            require(r.isEntailed(now),"edit visible after flush");
            OWLClass other = cls("Other");
            m.addAxiom(o,df.getOWLEquivalentClassesAxiom(other,forecastedStorm));
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Never"),df.getOWLNothing()));
            r.flush();
            require(r.getEquivalentClasses(forecastedStorm).contains(other),"equivalence");
            require(r.getUnsatisfiableClasses().contains(cls("Never")),"unsatisfiable class");
        } finally { r.dispose(); }
    }

    static void indexedHierarchy() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLClass a = cls("A"), b = cls("B"), c = cls("C"), d = cls("D"), alias = cls("Alias");
        m.addAxioms(o,Set.of(df.getOWLSubClassOfAxiom(a,b),df.getOWLSubClassOfAxiom(a,c),
            df.getOWLSubClassOfAxiom(b,d),df.getOWLSubClassOfAxiom(c,d),
            df.getOWLEquivalentClassesAxiom(b,alias,cls("Alias2"))));
        // Mix sparse leaf rows with a dense row for a common superclass.
        for (int i = 0; i < 160; i++) m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("Leaf"+i),a));
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            Set<OWLClass> middle = Set.of(b,c,alias,cls("Alias2"));
            require(r.getSuperClasses(a,true).getFlattened().equals(middle),"direct parents of diamond");
            require(r.getSubClasses(d,true).getFlattened().equals(middle),"direct children of diamond");
            require(r.getSubClasses(d,false).getFlattened().size()==166,"dense descendant index");
            require(r.getSuperClasses(df.getOWLObjectIntersectionOf(b,c),true).getFlattened().equals(middle),
                "anonymous direct parents");
            require(r.getEquivalentClasses(df.getOWLObjectIntersectionOf(b,alias)).getEntities()
                .equals(Set.of(b,alias,cls("Alias2"))),"anonymous equivalent group");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(a,df.getOWLNothing()));
            require(!r.isSatisfiable(a) && r.getBottomClassNode().contains(cls("Leaf20")),"bottom closure");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(df.getOWLThing(),a));
            require(!r.isConsistent(),"cached consistency after nonbuffered change");
            try {
                r.isEntailed(df.getOWLSubClassOfAxiom(a,b));
                throw new AssertionError("inconsistent entailment did not throw");
            } catch (InconsistentOntologyException expected) { /* OWLAPI contract */ }
        } finally { r.dispose(); }
    }

    static void dataKey() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(BASE+"a")), b = df.getOWLNamedIndividual(IRI.create(BASE+"b"));
        OWLClass c = cls("C"), d = cls("D");
        OWLDataProperty value = df.getOWLDataProperty(IRI.create(BASE+"value"));
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"role"));
        OWLDatatype integer = df.getOWLDatatype(IRI.create(Datatypes.XSD+"integer"));
        OWLDatatype decimal = df.getOWLDatatype(IRI.create(Datatypes.XSD+"decimal"));
        OWLDatatype seven = df.getOWLDatatype(IRI.create(BASE+"Seven"));
        m.addAxioms(o,new HashSet<>(Arrays.asList(
            df.getOWLDatatypeDefinitionAxiom(seven,df.getOWLDataOneOf(df.getOWLLiteral("7",integer))),
            df.getOWLDataPropertyRangeAxiom(value,seven),
            df.getOWLDataPropertyAssertionAxiom(value,a,df.getOWLLiteral("007",integer)),
            df.getOWLDataPropertyAssertionAxiom(value,b,df.getOWLLiteral("7.0",decimal)),
            df.getOWLHasKeyAxiom(d,value),df.getOWLClassAssertionAxiom(possible(c),a),
            df.getOWLSubClassOfAxiom(c,d),df.getOWLSubClassOfAxiom(c,
                df.getOWLObjectSomeValuesFrom(r,df.getOWLObjectIntersectionOf(df.getOWLObjectOneOf(b),d))),
            df.getOWLDifferentIndividualsAxiom(a,b))));
        OWLReasoner reasoner = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(reasoner.isConsistent(),"actual key values need not hold at the C witness");
            m.addAxioms(o,Set.of(
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(a),df.getOWLDataHasValue(value,df.getOWLLiteral("007",integer))),
                df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(b),df.getOWLDataHasValue(value,df.getOWLLiteral("7.0",decimal)))));
            require(!reasoner.isConsistent(),"cross-world key and canonical literal values");
            m.removeAxiom(o,df.getOWLDifferentIndividualsAxiom(a,b));
            require(reasoner.isConsistent(),"nonbuffering edit");
        } finally { reasoner.dispose(); }
    }

    static void importsAndRejection() throws Exception {
        OWLOntologyManager m = manager();
        IRI imported = IRI.create("https://example.org/weather");
        m.getIRIMappers().add(new SimpleIRIMapper(imported,IRI.create(new File("examples/weather.ttl"))));
        String text = "Prefix: : <"+BASE+">\nOntology: <urn:test:root>\nImport: <"+imported+">\n"
            +"Class: :Prediction\n SubClassOf: possible :Storm\n";
        OWLOntology o = m.loadOntologyFromOntologyDocument(new StringDocumentSource(text));
        OWLReasoner r = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            require(r.getSuperClasses(cls("Prediction"),false).containsEntity(cls("PossibleWeatherEvent")),"modal import closure");
            m.addAxiom(o,df.getOWLSubClassOfAxiom(cls("ForecastedStorm"),df.getOWLObjectComplementOf(cls("Storm"))));
            try { r.isConsistent(); throw new AssertionError("complement accepted"); }
            catch (ProfileViolation expected) {
                String message = expected.getMessage();
                require(message.contains("Axiom: ForecastedStorm SubClassOf not Storm")
                    && message.contains("Reason: Class negation")
                    && message.contains("Suggestion: Use DisjointClasses(ForecastedStorm Storm).")
                    && !message.contains("http"),message);
            }
        } finally { r.dispose(); }
    }
    static void profileRestrictions() throws Exception {
        OWLOntologyManager m = manager();
        OWLOntology o = m.createOntology();
        OWLObjectProperty r = df.getOWLObjectProperty(IRI.create(BASE+"r"));
        OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(BASE+"s"));
        OWLObjectProperty t = df.getOWLObjectProperty(IRI.create(BASE+"t"));
        OWLClassExpression body = possible(cls("WeatherEvent"));
        m.addAxiom(o,df.getOWLSubPropertyChainOfAxiom(Arrays.asList(r,s),t));
        m.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(t,body));
        OWLReasoner reasoner = new ReasonerInfo.Factory().createNonBufferingReasoner(o);
        try {
            try { reasoner.isConsistent(); throw new AssertionError("Missing chain-end range accepted"); }
            catch (ProfileViolation expected) {
                String message = expected.getMessage();
                require(message.contains("r o s") && message.contains("last property s")
                    && message.contains("s Range possible WeatherEvent")
                    && !message.contains("ModalOWLPossibilityMarker"),message);
            }
            m.addAxiom(o,df.getOWLObjectPropertyRangeAxiom(s,body));
            require(reasoner.isConsistent(),"structurally matching modal range");
        } finally { reasoner.dispose(); }
        String bad = "@prefix owl: <"+Datatypes.OWL+"> . [] owl:possibilityOf <urn:A>, <urn:B> .";
        try { m.loadOntologyFromOntologyDocument(new StringDocumentSource(bad)); throw new AssertionError("Two operands accepted"); }
        catch (OWLRuntimeException expected) { require(expected.getMessage().contains("operand"),expected.toString()); }
    }

    static String rejected(OWLAxiom... axioms) {
        try { new Compiler(Arrays.asList(axioms),List.of()); }
        catch (ProfileViolation e) { return e.getMessage(); }
        throw new AssertionError("Expected a profile violation for " + Arrays.toString(axioms));
    }

    static void profileMessages() {
        OWLClass storm = cls("Storm"), other = df.getOWLClass(IRI.create("https://elsewhere.org/#Storm"));
        String message = rejected(df.getOWLSubClassOfAxiom(storm,df.getOWLObjectComplementOf(other)));
        require(message.contains(storm.getIRI().toQuotedString()) && message.contains(other.getIRI().toQuotedString()),message);
        message = rejected(df.getOWLSubClassOfAxiom(storm,possible(df.getOWLObjectComplementOf(cls("ForecastedStorm")))));
        require(message.contains("possible (not ForecastedStorm)") && !message.contains("DisjointClasses"),message);
        OWLDatatype x = df.getOWLDatatype(IRI.create(BASE+"X")), y = df.getOWLDatatype(IRI.create(BASE+"Y"));
        require(rejected(df.getOWLDatatypeDefinitionAxiom(x,y),df.getOWLDatatypeDefinitionAxiom(y,x))
            .contains("acyclic"),"datatype cycle");
        require(rejected(df.getOWLDatatypeDefinitionAxiom(x,df.getIntegerOWLDatatype()),
            df.getOWLDatatypeDefinitionAxiom(x,df.getBooleanOWLDatatype())).contains("multiple definitions"),"duplicate definitions");
        OWLDataProperty top = df.getOWLTopDataProperty();
        message = rejected(df.getOWLSubClassOfAxiom(storm,df.getOWLDataSomeValuesFrom(top,df.getIntegerOWLDatatype())));
        require(message.contains("owl:topDataProperty") && message.contains("only as a superproperty"),message);
        new Compiler(List.of(df.getOWLSubDataPropertyOfAxiom(df.getOWLDataProperty(IRI.create(BASE+"d")),top)),List.of());
    }

    static String cliRejection(String... args) throws Exception {
        List<String> command = new ArrayList<>(List.of(Path.of(System.getProperty("java.home"),"bin","java").toString(),
            "-Dlogback.configurationFile=modalowl-cli-log.xml","-cp",System.getProperty("java.class.path"),Cli.class.getName()));
        command.addAll(Arrays.asList(args));
        Process child = new ProcessBuilder(command).start();
        String error = new String(child.getErrorStream().readAllBytes(),StandardCharsets.UTF_8);
        require(child.waitFor() == 1 && child.getInputStream().read() == -1,"unexpected profile exit or output");
        require(!error.contains("Exception") && !error.contains("\tat ") && !error.contains("ModalOWLPossibilityMarker"),error);
        return error;
    }

    static void cliProfileMessages() throws Exception {
        Path file = Files.createTempFile("modalowl-profile",".ttl");
        try {
            Files.writeString(file,Files.readString(Path.of("examples/weather.ttl"))
                + "\n:Storm rdfs:subClassOf [ a owl:Class ; owl:complementOf :ForecastedStorm ] .\n");
            String message = cliRejection("classify",file.toString());
            require(message.startsWith("Error: Ontology outside the Modal OWL profile.")
                && message.contains("Axiom: Storm SubClassOf not ForecastedStorm")
                && message.contains("Suggestion: Use DisjointClasses(Storm ForecastedStorm)."),message);
            message = cliRejection("subclass","examples/weather.ttl","Storm","possible (not ForecastedStorm)");
            require(message.startsWith("Error: Query outside the Modal OWL profile.")
                && message.contains("Expression: possible (not ForecastedStorm)") && !message.contains("SubClassOf"),message);
            Files.writeString(file,Files.readString(Path.of("examples/weather.ttl"))
                .replace("owl:possibilityOf :Storm","owl:possibilityOf :Storm, :WeatherEvent"));
            message = cliRejection("classify",file.toString());
            require(message.contains("owl:possibilityOf requires exactly one operand. Found 2.")
                && !message.contains("outside the Modal OWL profile"),message);
        } finally { Files.deleteIfExists(file); }
    }

    public static void main(String[] args) throws Exception {
        PointedTest.run();
        roundTrips();
        hierarchyAndChanges();
        indexedHierarchy();
        dataKey();
        importsAndRejection();
        profileRestrictions();
        profileMessages();
        cliProfileMessages();
        System.out.println("Point semantics, modal syntax, round trips, OWLAPI hierarchy, edits, keys, imports and rejection passed.");
    }
}
