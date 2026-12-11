package org.modalowl;

import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.OWLProfileViolation;
import org.semanticweb.owlapi.profiles.violations.*;
import org.semanticweb.owlapi.util.SimpleShortFormProvider;

/** A user-facing validation failure shared by the CLI and Protégé's reasoner dialog. */
final class ProfileViolation extends IllegalArgumentException {
    private ProfileViolation(Renderer renderer, OWLObject subject, String explanation) {
        super((subject instanceof OWLClassExpression
                ? "Query outside the Modal OWL profile.\n\nExpression: "
                : "Ontology outside the Modal OWL profile.\n\nAxiom: ")
            + renderer.show(subject) + "\nReason: " + explanation);
    }

    static ProfileViolation invalid(OWLObject subject, String reason) {
        return new ProfileViolation(new Renderer(subject.getSignature()),subject,reason);
    }

    static ProfileViolation describe(OWLProfileViolation violation, Set<OWLAxiom> source) {
        OWLAxiom axiom = violation.getAxiom();
        // The compiler checks query terms by temporarily putting them below owl:Thing.
        boolean query = axiom instanceof OWLSubClassOfAxiom && !source.contains(axiom);
        OWLObject subject = query ? ((OWLSubClassOfAxiom)axiom).getSubClass() : axiom;
        Renderer renderer = new Renderer(violation.getOntology().getSignature());
        return new ProfileViolation(renderer,subject,renderer.explain(violation,query));
    }

    /** Short names are safe only if they identify one IRI across the imports and query. */
    private static final class Renderer extends SimpleShortFormProvider {
        private final Set<String> ambiguous = new HashSet<>();
        Renderer(Set<OWLEntity> signature) {
            Map<String,IRI> seen = new HashMap<>();
            for (OWLEntity entity : signature) {
                String name = super.getShortForm(entity);
                IRI old = seen.putIfAbsent(name,entity.getIRI());
                if (old != null && !old.equals(entity.getIRI())) ambiguous.add(name);
            }
        }

        @Override public String getShortForm(OWLEntity entity) {
            String name = super.getShortForm(entity);
            if (ambiguous.contains(name)) return entity.getIRI().toQuotedString();
            if (entity.isBuiltIn() && entity.getIRI().toString().startsWith(Datatypes.XSD)) return "xsd:" + name;
            if (entity.isBuiltIn() && entity.getIRI().toString().startsWith(Datatypes.OWL)) return "owl:" + name;
            return name.equals("possible") ? "'possible'" : name;
        }

        String show(OWLObject object) {
            if (object instanceof OWLDatatypeDefinitionAxiom) {
                OWLDatatypeDefinitionAxiom definition = (OWLDatatypeDefinitionAxiom)object;
                return show(definition.getDatatype()) + " EquivalentTo " + show(definition.getDataRange());
            }
            return Manchester.render(object,this);
        }

        String explain(OWLProfileViolation v, boolean query) {
            OWLAxiom ax = v.getAxiom();
            // Some axiom-level violations have no expression, and OWLAPI throws
            // if getExpression() is called on one of those reports.
            if (v instanceof LastPropertyInChainNotInImposedRange) {
                OWLSubPropertyChainOfAxiom chain = (OWLSubPropertyChainOfAxiom)ax;
                List<OWLObjectPropertyExpression> roles = chain.getPropertyChain();
                String last = show(roles.get(roles.size()-1));
                OWLObjectPropertyRangeAxiom imposed = ((LastPropertyInChainNotInImposedRange)v).getExpression();
                String range = show(imposed.getRange());
                String via = imposed.getProperty().equals(chain.getSuperProperty()) ? "" :
                    " (inherited from " + show(imposed.getProperty()) + ")";
                return "The chain's last property " + last + " must have the range " + range
                    + " required by " + show(chain.getSuperProperty()) + via + "."
                    + "\nSuggestion: If intended, add " + last + " Range " + range
                    + ". Otherwise revise the chain or the range.";
            }
            if (v instanceof UseOfObjectOneOfWithMultipleIndividuals || v instanceof UseOfDataOneOfWithMultipleLiterals)
                return "OWL 2 EL permits only one member in an enumeration."
                    + "\nSuggestion: Use a singleton or reformulate the alternatives.";
            if (v instanceof UseOfIllegalClassExpression) {
                OWLClassExpression c = ((UseOfIllegalClassExpression)v).getExpression();
                if (c instanceof OWLObjectComplementOf) {
                    String reason = "Class negation is unsupported in OWL 2 EL.";
                    // Only a top-level negative superclass is equivalent to disjointness.
                    if (!query && ax instanceof OWLSubClassOfAxiom && ((OWLSubClassOfAxiom)ax).getSuperClass().equals(c)) {
                        OWLClassExpression left = ((OWLSubClassOfAxiom)ax).getSubClass();
                        OWLClassExpression right = ((OWLObjectComplementOf)c).getOperand();
                        if (left.equals(right)) return reason + "\nSuggestion: Use " + show(left) + " SubClassOf owl:Nothing.";
                        if (left.isAnonymous() || right.isAnonymous())
                            return reason + "\nSuggestion: Declare " + show(left) + " disjoint with " + show(right) + ".";
                        return reason + "\nSuggestion: Use DisjointClasses(" + show(left) + " " + show(right) + ").";
                    }
                    return reason + "\nSuggestion: Reformulate the expression without 'not'.";
                }
                if (c instanceof OWLObjectUnionOf) {
                    String reason = "Class union ('or') is unsupported in OWL 2 EL.";
                    if (!query && ax instanceof OWLSubClassOfAxiom && ((OWLSubClassOfAxiom)ax).getSubClass().equals(c))
                        return reason + "\nSuggestion: Split the subclass axiom into one inclusion per alternative.";
                    return reason + "\nSuggestion: Reformulate the expression without 'or'.";
                }
                if (c instanceof OWLObjectAllValuesFrom || c instanceof OWLDataAllValuesFrom)
                    return "Universal restrictions ('only') are unsupported in OWL 2 EL."
                        + "\nSuggestion: Use 'some' only if you mean that at least one matching value exists.";
                if (c instanceof OWLCardinalityRestriction) {
                    String reason = "Cardinality restrictions are unsupported in OWL 2 EL.";
                    if ((c instanceof OWLObjectMinCardinality || c instanceof OWLDataMinCardinality)
                            && ((OWLCardinalityRestriction<?>)c).getCardinality() == 1)
                        return reason + "\nSuggestion: Replace 'min 1' with 'some' using the same filler.";
                    return reason + "\nSuggestion: Use a profile that supports counts if this constraint is required.";
                }
                return c.getClassExpressionType().getName() + " is unsupported in OWL 2 EL.";
            }
            if (v instanceof UseOfIllegalAxiom)
                return ((UseOfIllegalAxiom)v).getExpression().getName() + " axioms are unsupported in OWL 2 EL."
                    + "\nSuggestion: Remove this axiom or express the constraint using supported constructs.";
            if (v instanceof UseOfObjectPropertyInverse)
                return "Inverse properties are unsupported in OWL 2 EL."
                    + "\nSuggestion: Express the relationship in the forward direction.";
            if (v instanceof UseOfNonSimplePropertyInObjectHasSelf)
                return "A self restriction requires a simple object property."
                    + "\nSuggestion: Check the property's transitivity, chains and subproperties.";
            if (v instanceof UseOfPropertyInChainCausesCycle)
                return "This chain creates an invalid cycle in the property hierarchy."
                    + "\nSuggestion: Check the chain and its subproperty dependencies.";
            if (v instanceof UseOfAnonymousIndividual)
                return "OWL 2 EL requires named individuals.\nSuggestion: Give the anonymous individual an IRI.";
            if (v instanceof CycleInDatatypeDefinition)
                return "Datatype definitions must be acyclic.\nSuggestion: Break the cycle in the datatype definitions.";
            if (v instanceof UseOfIllegalDataRange || v instanceof UseOfUnknownDatatype)
                return "OWL 2 EL does not support the data range " + show((OWLObject)v.getExpression()) + "."
                    + "\nSuggestion: Use an allowed datatype, a singleton literal or an intersection of supported ranges.";
            if (v instanceof LexicalNotInLexicalSpace)
                return "The literal is invalid for " + show(((LexicalNotInLexicalSpace)v).getExpression().getDatatype())
                    + ".\nSuggestion: Correct its spelling or datatype.";
            if (v instanceof IllegalPunning || v instanceof DatatypeIRIAlsoUsedAsClassIRI)
                return "An IRI has incompatible entity types.\nSuggestion: Give the conflicting entities separate IRIs.";
            String rule = v.getClass().getSimpleName().replaceAll("([a-z])([A-Z])","$1 $2");
            return rule + ".";
        }
    }
}
