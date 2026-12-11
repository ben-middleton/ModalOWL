package org.modalowl;

import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.OWLParserException;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

public final class Cli {
    public static void main(String[] args) throws Exception {
        try { run(args); }
        catch (IllegalArgumentException | OWLParserException e) {
            System.err.println("Error: " + e.getMessage());
            System.exit(1);
        }
    }

    private static void run(String[] args) throws Exception {
        if (!(args.length == 4 && args[0].equals("subclass") || args.length == 2 && args[0].equals("classify")))
            throw new IllegalArgumentException("Usage: modalowl subclass FILE LHS RHS | classify FILE");
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        ModalFormats.install(manager);
        OWLOntology o;
        try { o = manager.loadOntologyFromOntologyDocument(new File(args[1])); }
        catch (OWLRuntimeException e) {
            throw new IllegalArgumentException("Cannot read " + args[1] + ".\nReason: " + e.getMessage(),e);
        }
        ModalReasoner reasoner = new ModalReasoner(o,new SimpleConfiguration(),BufferingMode.BUFFERING);
        try {
            if (args[0].equals("subclass")) {
                Expressions language = new Expressions(o);
                System.out.println(reasoner.isEntailed(manager.getOWLDataFactory().getOWLSubClassOfAxiom(
                    language.parse(args[2]),language.parse(args[3]))));
            } else {
                Hierarchy hierarchy = reasoner.hierarchy(manager.getOWLDataFactory().getOWLThing());
                Set<OWLClass> classes = new TreeSet<>();
                for (OWLOntology part : o.getImportsClosure()) classes.addAll(part.getClassesInSignature());
                PrintWriter out = new PrintWriter(new BufferedWriter(new OutputStreamWriter(System.out)));
                Map<OWLClass,String> quoted = new HashMap<>();
                for (OWLClass a : classes) {
                    String prefix = a.getIRI().toQuotedString() + " SubClassOf ";
                    hierarchy.superclasses(a).forEach(b -> {
                        out.print(prefix);
                        out.println(quoted.computeIfAbsent(b,c -> c.getIRI().toQuotedString()));
                    });
                }
                out.flush();
                if (out.checkError()) throw new IOException("Could not write the class hierarchy");
            }
        } catch (InconsistentOntologyException e) {
            System.out.println("inconsistent");
        } finally { reasoner.dispose(); }
    }
}
