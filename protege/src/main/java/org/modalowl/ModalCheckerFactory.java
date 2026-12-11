package org.modalowl;

import java.util.*;
import org.protege.editor.owl.model.OWLModelManager;
import org.protege.editor.owl.model.classexpression.OWLExpressionParserException;
import org.protege.editor.owl.model.parser.ProtegeOWLEntityChecker;
import org.protege.editor.owl.ui.clsdescriptioneditor.*;
import org.semanticweb.owlapi.manchestersyntax.parser.ManchesterOWLSyntaxParserImpl;
import org.semanticweb.owlapi.manchestersyntax.renderer.ParserException;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.mansyntax.ManchesterOWLSyntaxParser;

/** Checkers used by the stock class description, expression list and GCI dialogs. */
final class ModalCheckerFactory implements OWLExpressionCheckerFactory {
    private final OWLModelManager model;
    private final OWLExpressionCheckerFactory original;

    ModalCheckerFactory(OWLModelManager model, OWLExpressionCheckerFactory original) {
        this.model = model;
        this.original = original;
    }

    @FunctionalInterface
    private interface Parse<T> {
        T apply(ManchesterOWLSyntaxParser parser) throws OWLExpressionParserException;
    }

    private <T> OWLExpressionChecker<T> checker(OWLExpressionChecker<T> ordinary, Parse<T> parse) {
        return new OWLExpressionChecker<T>() {
            public void check(String text) throws OWLExpressionParserException { createObject(text); }
            public T createObject(String text) throws OWLExpressionParserException {
                Manchester.Translation translation;
                try { translation = Manchester.translate(text); }
                catch (IllegalArgumentException e) {
                    throw new OWLExpressionParserException(e.getMessage(),text.length(),text.length(),
                        true,false,false,false,false,false,Collections.singleton("possible"));
                }
                if (!translation.changed()) return ordinary.createObject(text);
                OWLDataFactory df = model.getOWLDataFactory();
                ManchesterOWLSyntaxParser parser = new ManchesterOWLSyntaxParserImpl(
                    model.getOWLOntologyManager()::getOntologyLoaderConfiguration,df);
                // Resolve labels, imports, and newly declared entities with the
                // same live finder as Protégé, including on the first modal edit.
                parser.setOWLEntityChecker(new ProtegeOWLEntityChecker(model.getOWLEntityFinder()) {
                    public OWLObjectProperty getOWLObjectProperty(String name) {
                        if (Manchester.ROLE.equals(name)) return df.getOWLObjectProperty(Compiler.MODAL_ROLE);
                        return super.getOWLObjectProperty(name);
                    }
                });
                parser.setStringToParse(translation.text);
                try { return parse.apply(parser); }
                catch (ParserException e) {
                    String token = e.getCurrentToken();
                    int start = translation.sourceOffset(e.getStartPos());
                    int end = translation.sourceOffset(e.getStartPos() + ("<EOF>".equals(token) ? 0 : token.length()));
                    String message = "Expected a Manchester expression at " +
                        (end > start ? "'" + text.substring(start,end) + "'" : "position " + (start+1));
                    throw new OWLExpressionParserException(message,start,end,e.isClassNameExpected(),
                        e.isObjectPropertyNameExpected(),e.isDataPropertyNameExpected(),e.isIndividualNameExpected(),
                        e.isDatatypeNameExpected(),e.isAnnotationPropertyNameExpected(),e.getExpectedKeywords());
                }
            }
        };
    }

    public OWLExpressionChecker<OWLClassExpression> getOWLClassExpressionChecker() {
        return checker(original.getOWLClassExpressionChecker(),ManchesterOWLSyntaxParser::parseClassExpression);
    }
    public OWLExpressionChecker<Set<OWLClassExpression>> getOWLClassExpressionSetChecker() {
        return checker(original.getOWLClassExpressionSetChecker(),ManchesterOWLSyntaxParser::parseClassExpressionList);
    }
    public OWLExpressionChecker<OWLClassAxiom> getClassAxiomChecker() {
        return checker(original.getClassAxiomChecker(),parser -> {
            OWLAxiom axiom = parser.parseAxiom();
            if (axiom instanceof OWLClassAxiom) return (OWLClassAxiom)axiom;
            throw new OWLExpressionParserException("Expected a class axiom",0,0,true,false,false,false,false,false,
                Collections.emptySet());
        });
    }
    public OWLExpressionChecker<List<OWLObjectPropertyExpression>> getPropertyChainChecker() { return original.getPropertyChainChecker(); }
    public OWLExpressionChecker<SWRLRule> getSWRLChecker() { return original.getSWRLChecker(); }
    public OWLExpressionChecker<Set<OWLPropertyExpression>> getPropertySetChecker() { return original.getPropertySetChecker(); }
    public OWLExpressionChecker<Set<OWLObjectPropertyExpression>> getObjectPropertySetChecker() { return original.getObjectPropertySetChecker(); }
}
