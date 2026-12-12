package org.modalowl;

import java.util.*;
import java.util.function.Function;
import java.util.stream.Collectors;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;

/** Translates the import closure once per native batch. OWL structural equality
 * interns repeated expressions, including modal operands in chain ranges. */
final class Compiler {
    static final IRI MODAL_ROLE = IRI.create(Datatypes.OWL + "ModalOWLPossibilityMarker");
    final StringBuilder program = new StringBuilder();
    private final OWLDataFactory df = OWLManager.getOWLDataFactory();
    private final Map<OWLClassExpression,Integer> concepts = new HashMap<>();
    private final Map<OWLObjectPropertyExpression,Integer> objects = new HashMap<>();
    private final Map<OWLDataPropertyExpression,Integer> data = new HashMap<>();
    private int nextConcept = 2;
    private Integer actualMarker;
    private final Datatypes types = new Datatypes();

    Compiler(Collection<OWLAxiom> source, Collection<? extends OWLClassExpression> queries) {
        concepts.put(df.getOWLThing(),0);
        concepts.put(df.getOWLNothing(),1);
        objects.put(df.getOWLTopObjectProperty(),0);
        objects.put(df.getOWLBottomObjectProperty(),1);
        data.put(df.getOWLTopDataProperty(),0);
        data.put(df.getOWLBottomDataProperty(),1);
        Set<OWLAxiom> axioms = new HashSet<>();
        for (OWLAxiom a : source) axioms.add(a.getAxiomWithoutAnnotations());
        for (OWLAxiom a : axioms)
            if (a instanceof OWLDatatypeDefinitionAxiom) types.define((OWLDatatypeDefinitionAxiom) a);
        validate(axioms,queries);
        for (OWLAxiom a : axioms) {
            for (OWLNamedIndividual i : a.getIndividualsInSignature()) expr(df.getOWLObjectOneOf(i));
            axiom(a);
        }
        for (OWLClassExpression c : queries) expr(c);
    }

    private void validate(Set<OWLAxiom> axioms, Collection<? extends OWLClassExpression> queries) {
        try {
            OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
            Set<OWLAxiom> validation = new HashSet<>(axioms);
            for (OWLClassExpression c : queries) {
                if (c.isAnonymous()) validation.add(df.getOWLSubClassOfAxiom(c,df.getOWLThing()));
                else validation.add(df.getOWLDeclarationAxiom(c.asOWLClass()));
            }
            // The abstract syntax already resolves entity kinds, including
            // fresh query classes. Validate EL grammar and global restrictions.
            Set<OWLEntity> signature = new HashSet<>();
            for (OWLAxiom axiom : validation) {
                Set<OWLEntity> entities = axiom.getSignature();
                signature.addAll(entities);
                // OWLAPI 4 misses some uses in class expressions. Report the source
                // axiom here before the native protocol loses the property names.
                if (axiom.isLogicalAxiom() && entities.contains(df.getOWLTopDataProperty())
                        && !(axiom instanceof OWLSubDataPropertyOfAxiom
                            && ((OWLSubDataPropertyOfAxiom)axiom).getSuperProperty().isOWLTopDataProperty()
                            && !((OWLSubDataPropertyOfAxiom)axiom).getSubProperty().isOWLTopDataProperty())) {
                    OWLObject subject = axioms.contains(axiom) ? axiom : ((OWLSubClassOfAxiom)axiom).getSubClass();
                    throw ProfileViolation.invalid(subject,"owl:topDataProperty is allowed only as a superproperty."
                        + "\nSuggestion: Use a named data property in this position.");
                }
            }
            for (OWLEntity e : signature)
                if (!e.isBuiltIn()) validation.add(df.getOWLDeclarationAxiom(e));
            OWLProfileReport report = new OWL2ELProfile().checkOntology(manager.createOntology(validation));
            for (OWLProfileViolation v : report.getViolations()) {
                if (v instanceof org.semanticweb.owlapi.profiles.violations.UseOfReservedVocabularyForObjectPropertyIRI
                        && df.getOWLObjectProperty(MODAL_ROLE).equals(v.getExpression())) continue;
                // OWLAPI 4 checks even defined names against the primitive list.
                // Each definition is compiled below, after checking its body and
                // reporting any definition cycles at their original axioms.
                if (v instanceof org.semanticweb.owlapi.profiles.violations.UseOfIllegalDataRange
                        && types.isDefined(v.getExpression())) continue;
                throw ProfileViolation.describe(v,axioms);
            }
        } catch (OWLOntologyCreationException e) { throw new IllegalArgumentException(e); }
    }

    private void emit(String s) { program.append(s).append('\n'); }

    private int object(OWLObjectPropertyExpression p) {
        if (p.isAnonymous() || p.asOWLObjectProperty().getIRI().equals(MODAL_ROLE))
            throw new IllegalArgumentException("Invalid object property in this position: " + p);
        return objects.computeIfAbsent(p,k -> objects.size());
    }
    private int data(OWLDataPropertyExpression p) { return data.computeIfAbsent(p,k -> data.size()); }

    private static <T> String ids(Collection<T> items, Function<T,Integer> fn) {
        return items.stream().map(fn).map(Object::toString).collect(Collectors.joining(" "));
    }

    boolean contains(OWLClassExpression c) { return concepts.containsKey(c); }
    int nominal(OWLIndividual a) { return expr(df.getOWLObjectOneOf(a)); }

    int expr(OWLClassExpression c) {
        Integer known = concepts.get(c);
        if (known != null) return known;
        String def;
        if (c instanceof OWLClass) def = "atom";
        else if (c instanceof OWLObjectOneOf && ((OWLObjectOneOf)c).getIndividuals().size() == 1)
            def = "nom";
        else if (c instanceof OWLObjectIntersectionOf)
            def = "and " + ids(((OWLObjectIntersectionOf)c).getOperands(),this::expr);
        else if (c instanceof OWLObjectSomeValuesFrom) {
            OWLObjectSomeValuesFrom e = (OWLObjectSomeValuesFrom)c;
            boolean possible = !e.getProperty().isAnonymous() && e.getProperty().asOWLObjectProperty().getIRI().equals(MODAL_ROLE);
            def = (possible ? "possible " : "some " + object(e.getProperty()) + " ") + expr(e.getFiller());
        } else if (c instanceof OWLObjectHasSelf) def = "self " + object(((OWLObjectHasSelf)c).getProperty());
        else if (c instanceof OWLHasValueRestriction)
            return expr(((OWLHasValueRestriction<?>)c).asSomeValuesFrom());
        else if (c instanceof OWLDataSomeValuesFrom) {
            OWLDataSomeValuesFrom e = (OWLDataSomeValuesFrom)c;
            def = "data " + data(e.getProperty()) + " " + types.range(e.getFiller());
        } else throw new IllegalArgumentException("Outside the Modal OWL class grammar: " + c);
        int id = define(def);
        concepts.put(c,id);
        return id;
    }

    private int define(String definition) {
        emit("def " + definition);
        return nextConcept++;
    }

    static boolean negative(OWLPropertyAssertionAxiom<?,?> fact) {
        return fact instanceof OWLNegativeObjectPropertyAssertionAxiom
            || fact instanceof OWLNegativeDataPropertyAssertionAxiom;
    }

    static OWLClassExpression value(OWLDataFactory df, OWLPropertyAssertionAxiom<?,?> fact) {
        if (fact.getProperty() instanceof OWLObjectPropertyExpression)
            return df.getOWLObjectHasValue((OWLObjectPropertyExpression)fact.getProperty(),(OWLIndividual)fact.getObject());
        return df.getOWLDataHasValue((OWLDataPropertyExpression)fact.getProperty(),(OWLLiteral)fact.getObject());
    }

    private void propertyAssertion(OWLPropertyAssertionAxiom<?,?> fact) {
        int subject = nominal(fact.getSubject());
        int restriction = expr(value(df,fact));
        if (!negative(fact)) {
            emit("actual " + subject + " " + restriction);
            return;
        }
        // A private class can be empty everywhere else. Guard each denial
        // with its own nominal so different subjects can share the marker.
        if (actualMarker == null) actualMarker = define("atom");
        emit("actual " + subject + " " + actualMarker);
        int clash = define("and " + actualMarker + " " + subject + " " + restriction);
        emit("sub " + clash + " 1");
    }

    private void sub(OWLClassExpression a, OWLClassExpression b) { emit("sub " + expr(a) + " " + expr(b)); }

    private void forbid(OWLClassExpression a, OWLClassExpression b) {
        sub(a.equals(b) ? a : df.getOWLObjectIntersectionOf(a,b),df.getOWLNothing());
    }

    private void axiom(OWLAxiom a) {
        if (!a.isLogicalAxiom()) return;
        // Handle actual facts before OWLSubClassOfAxiomShortCut makes them necessary.
        if (a instanceof OWLClassAssertionAxiom) {
            OWLClassAssertionAxiom e = (OWLClassAssertionAxiom)a;
            emit("actual " + nominal(e.getIndividual()) + " " + expr(e.getClassExpression()));
        } else if (a instanceof OWLSubClassOfAxiom) {
            OWLSubClassOfAxiom e = (OWLSubClassOfAxiom)a;
            sub(e.getSubClass(),e.getSuperClass());
        } else if (a instanceof OWLPropertyAssertionAxiom) {
            propertyAssertion((OWLPropertyAssertionAxiom<?,?>)a);
        } else if (a instanceof OWLDifferentIndividualsAxiom || a instanceof OWLSameIndividualAxiom) {
            List<OWLIndividual> names = ((OWLNaryIndividualAxiom)a).getIndividualsAsList();
            for (int i = 1; i < names.size(); i++) {
                OWLClassExpression x = df.getOWLObjectOneOf(names.get(i));
                if (a instanceof OWLSameIndividualAxiom) sub(x,df.getOWLObjectOneOf(names.get(0)));
                else for (int j = 0; j < i; j++) forbid(x,df.getOWLObjectOneOf(names.get(j)));
            }
        } else if (a instanceof OWLEquivalentClassesAxiom || a instanceof OWLDisjointClassesAxiom) {
            List<OWLClassExpression> cs = ((OWLNaryClassAxiom)a).getClassExpressionsAsList();
            for (int i = 1; i < cs.size(); i++) {
                if (a instanceof OWLEquivalentClassesAxiom) {
                    sub(cs.get(i),cs.get(0));
                    sub(cs.get(0),cs.get(i));
                } else for (int j = 0; j < i; j++) forbid(cs.get(i),cs.get(j));
            }
        } else if (a instanceof OWLObjectPropertyRangeAxiom) {
            OWLObjectPropertyRangeAxiom e = (OWLObjectPropertyRangeAxiom)a;
            emit("range " + object(e.getProperty()) + " " + expr(e.getRange()));
        } else if (a instanceof OWLDataPropertyRangeAxiom) {
            OWLDataPropertyRangeAxiom e = (OWLDataPropertyRangeAxiom)a;
            emit("drange " + data(e.getProperty()) + " " + types.range(e.getRange()));
        } else if (a instanceof OWLSubPropertyChainOfAxiom) {
            OWLSubPropertyChainOfAxiom e = (OWLSubPropertyChainOfAxiom)a;
            emit("chain " + object(e.getSuperProperty()) + " " + ids(e.getPropertyChain(),this::object));
        } else if (a instanceof OWLSubObjectPropertyOfAxiom) {
            OWLSubObjectPropertyOfAxiom e = (OWLSubObjectPropertyOfAxiom)a;
            emit("chain " + object(e.getSuperProperty()) + " " + object(e.getSubProperty()));
        } else if (a instanceof OWLReflexiveObjectPropertyAxiom) {
            emit("chain " + object(((OWLReflexiveObjectPropertyAxiom)a).getProperty()));
        } else if (a instanceof OWLTransitiveObjectPropertyAxiom) {
            int r = object(((OWLTransitiveObjectPropertyAxiom)a).getProperty());
            emit("chain " + r + " " + r + " " + r);
        } else if (a instanceof OWLEquivalentObjectPropertiesAxiom)
            ((OWLEquivalentObjectPropertiesAxiom)a).asSubObjectPropertyOfAxioms().forEach(this::axiom);
        else if (a instanceof OWLEquivalentDataPropertiesAxiom)
            ((OWLEquivalentDataPropertiesAxiom)a).asSubDataPropertyOfAxioms().forEach(this::axiom);
        else if (a instanceof OWLSubDataPropertyOfAxiom) {
            OWLSubDataPropertyOfAxiom e = (OWLSubDataPropertyOfAxiom)a;
            emit("dsub " + data(e.getSubProperty()) + " " + data(e.getSuperProperty()));
        } else if (a instanceof OWLFunctionalDataPropertyAxiom)
            emit("functional " + data(((OWLFunctionalDataPropertyAxiom)a).getProperty()));
        else if (a instanceof OWLHasKeyAxiom) {
            OWLHasKeyAxiom k = (OWLHasKeyAxiom)a;
            emit("key " + expr(k.getClassExpression()) + " " + ids(k.getObjectPropertyExpressions(),this::object)
                 + " / " + ids(k.getDataPropertyExpressions(),this::data));
        } else if (a instanceof OWLDatatypeDefinitionAxiom) types.range(((OWLDatatypeDefinitionAxiom)a).getDatatype());
        else if (a instanceof OWLSubClassOfAxiomShortCut) axiom(((OWLSubClassOfAxiomShortCut)a).asOWLSubClassOfAxiom());
        else throw new IllegalArgumentException("Unsupported axiom: " + a);
    }
}
