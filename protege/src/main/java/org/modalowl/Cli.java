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
        String command = args.length == 0 ? "" : args[0];
        if (!(args.length == 4 && (command.equals("subclass") || command.equals("instance"))
                || args.length == 3 && command.equals("satisfiable")
                || args.length == 2 && (command.equals("classify") || command.equals("consistent"))))
            throw new IllegalArgumentException("Usage: modalowl subclass FILE LHS RHS | instance FILE INDIVIDUAL CLASS"
                + " | consistent FILE | satisfiable FILE CLASS | classify FILE");
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        ModalFormats.install(manager);
        OWLOntology o;
        try { o = manager.loadOntologyFromOntologyDocument(new File(args[1])); }
        catch (OWLRuntimeException e) {
            throw new IllegalArgumentException("Cannot read " + args[1] + ".\nReason: " + e.getMessage(),e);
        }
        ModalReasoner reasoner = new ModalReasoner(o,new SimpleConfiguration(),BufferingMode.BUFFERING);
        try {
            if (command.equals("consistent")) {
                System.out.println(reasoner.isConsistent());
            } else if (command.equals("satisfiable")) {
                System.out.println(reasoner.isSatisfiable(new Expressions(o).parse(args[2])));
            } else if (command.equals("instance")) {
                Expressions language = new Expressions(o);
                OWLNamedIndividual a = language.getOWLIndividual(args[2]);
                if (a == null) throw new IllegalArgumentException("Unknown individual " + args[2]);
                System.out.println(reasoner.isEntailed(manager.getOWLDataFactory().getOWLClassAssertionAxiom(
                    language.parse(args[3]),a)));
            } else if (command.equals("subclass")) {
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
