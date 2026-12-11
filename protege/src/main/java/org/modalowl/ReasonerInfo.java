package org.modalowl;

import org.protege.editor.owl.model.inference.AbstractProtegeOWLReasonerInfo;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.reasoner.*;

public final class ReasonerInfo extends AbstractProtegeOWLReasonerInfo {
    public BufferingMode getRecommendedBuffering() { return BufferingMode.BUFFERING; }
    public OWLReasonerFactory getReasonerFactory() { return new Factory(); }

    public static final class Factory implements OWLReasonerFactory {
        public String getReasonerName() { return "Modal OWL"; }
        public OWLReasoner createReasoner(OWLOntology o) { return createReasoner(o,new SimpleConfiguration()); }
        public OWLReasoner createNonBufferingReasoner(OWLOntology o) { return createNonBufferingReasoner(o,new SimpleConfiguration()); }
        public OWLReasoner createReasoner(OWLOntology o, OWLReasonerConfiguration c) {
            return new ModalReasoner(o,c,BufferingMode.BUFFERING);
        }
        public OWLReasoner createNonBufferingReasoner(OWLOntology o, OWLReasonerConfiguration c) {
            return new ModalReasoner(o,c,BufferingMode.NON_BUFFERING);
        }
    }
}
