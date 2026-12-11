package org.modalowl;

import java.util.Set;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.OWLReasonerBase;

/** The public OWLAPI covers several services beyond class classification. */
abstract class ClassReasonerBase extends OWLReasonerBase {
    ClassReasonerBase(OWLOntology o, OWLReasonerConfiguration config, BufferingMode mode) { super(o,config,mode); }
    private UnsupportedOperationException unsupported() {
        return new UnsupportedOperationException("Modal OWL provides class subsumption and the inferred class hierarchy");
    }
    public NodeSet<OWLClass> getDisjointClasses(OWLClassExpression entity) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getTopObjectPropertyNode() { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getBottomObjectPropertyNode() { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getSubObjectProperties(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getSuperObjectProperties(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getEquivalentObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLObjectPropertyExpression> getDisjointObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public Node<OWLObjectPropertyExpression> getInverseObjectProperties(OWLObjectPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLClass> getObjectPropertyDomains(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLClass> getObjectPropertyRanges(OWLObjectPropertyExpression entity, boolean argument) { throw unsupported(); }
    public Node<OWLDataProperty> getTopDataPropertyNode() { throw unsupported(); }
    public Node<OWLDataProperty> getBottomDataPropertyNode() { throw unsupported(); }
    public NodeSet<OWLDataProperty> getSubDataProperties(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLDataProperty> getSuperDataProperties(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public Node<OWLDataProperty> getEquivalentDataProperties(OWLDataProperty entity) { throw unsupported(); }
    public NodeSet<OWLDataProperty> getDisjointDataProperties(OWLDataPropertyExpression entity) { throw unsupported(); }
    public NodeSet<OWLClass> getDataPropertyDomains(OWLDataProperty entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLClass> getTypes(OWLNamedIndividual entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLNamedIndividual> getInstances(OWLClassExpression entity, boolean argument) { throw unsupported(); }
    public NodeSet<OWLNamedIndividual> getObjectPropertyValues(OWLNamedIndividual entity, OWLObjectPropertyExpression argument) { throw unsupported(); }
    public Set<OWLLiteral> getDataPropertyValues(OWLNamedIndividual entity, OWLDataProperty argument) { throw unsupported(); }
    public Node<OWLNamedIndividual> getSameIndividuals(OWLNamedIndividual entity) { throw unsupported(); }
    public NodeSet<OWLNamedIndividual> getDifferentIndividuals(OWLNamedIndividual entity) { throw unsupported(); }
}
