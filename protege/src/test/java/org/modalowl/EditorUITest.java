package org.modalowl;

import java.awt.Component;
import java.awt.Container;
import java.io.File;
import java.nio.file.*;
import java.util.*;
import javax.swing.*;
import org.protege.editor.core.ProtegeManager;
import org.protege.editor.core.editorkit.EditorKitManager;
import org.protege.editor.owl.*;
import org.protege.editor.owl.model.*;
import org.protege.editor.owl.model.classexpression.OWLExpressionParserException;
import org.protege.editor.owl.model.io.OntologyLoader;
import org.protege.editor.owl.ui.clsdescriptioneditor.*;
import org.protege.editor.owl.ui.editor.OWLObjectEditor;
import org.protege.editor.owl.ui.frame.*;
import org.protege.editor.owl.ui.frame.cls.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.RDFXMLDocumentFormat;
import org.semanticweb.owlapi.formats.TurtleDocumentFormat;
import org.semanticweb.owlapi.io.IRIDocumentSource;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.io.StringDocumentTarget;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

public final class EditorUITest {
    private static void require(boolean condition, String message) {
        if (!condition) throw new AssertionError(message);
    }

    /** Also runs without a window server, against the actual Desktop service fields. */
    public static void headless() throws Exception {
        OWLModelManagerImpl model = new OWLModelManagerImpl();
        OWLExpressionCheckerFactory original = model.getOWLExpressionCheckerFactory();
        try (EditorSyntax syntax = new EditorSyntax(model)) {
            require(model.getOWLExpressionCheckerFactory() instanceof ModalCheckerFactory,"stock checker installation");
        }
        require(model.getOWLExpressionCheckerFactory() == original,"stock checker restoration");
        try (DesktopParsers first = DesktopParsers.install()) {
            try (DesktopParsers second = DesktopParsers.install()) {
                checkOpenManager("examples/weather.ttl");
            }
            checkOpenManager("examples/weather.omn");
            OWLOntologyManager reader = OWLManager.createOWLOntologyManager();
            OWLOntology plain = reader.loadOntologyFromOntologyDocument(new StringDocumentSource(
                "@prefix owl: <http://www.w3.org/2002/07/owl#> . <urn:test:plain> a owl:Ontology ."));
            require(!(reader.getOntologyFormat(plain) instanceof ModalFormats.Format),"ordinary Turtle parser");
        }
        checkUnregistered();
    }

    private static void checkOpenManager(String file) throws Exception {
        OWLOntologyManager reader = OntologyLoader.createInterceptingManager(() -> {});
        OWLOntology opened = reader.loadOntologyFromOntologyDocument(new IRIDocumentSource(IRI.create(new File(file))));
        require(opened.containsObjectPropertyInSignature(Compiler.MODAL_ROLE),"Open parser for " + file);
        require(reader.getOntologyFormat(opened) instanceof ModalFormats.Format,"Open format for " + file);
    }

    private static void checkUnregistered() {
        for (OWLOntologyManager manager : List.of(OWLManager.createConcurrentOWLOntologyManager(),
                OWLManager.createOWLOntologyManager())) {
            manager.getOntologyParsers().forEach(factory ->
                require(!(factory instanceof ModalFormats.ParserFactory),"parser registration after last window closed"));
        }
    }

    public static void run() throws Exception {
        SwingUtilities.invokeAndWait(() -> {
            OWLEditorKit kit = new OWLEditorKit(new OWLEditorKitFactory());
            EditorKitManager kits = ProtegeManager.getInstance().getEditorKitManager();
            try {
                exerciseEditors(kit);
                exerciseOpen(kit);
            }
            catch (Exception e) { throw new AssertionError(e); }
            finally { kits.removeEditorKit(kit); kit.dispose(); }
        });
        checkUnregistered();
    }

    private static void exerciseOpen(OWLEditorKit kit) throws Exception {
        OWLModelManager model = kit.getOWLModelManager();
        // Report parser failures to the test instead of waiting on an error dialog.
        model.setLoadErrorHandler(null);
        // Avoid a source-change prompt when the rapid sequence of progress
        // dialogs refocuses the workspace before Save has recorded its timestamp.
        SwingUtilities.getWindowAncestor(kit.getOWLWorkspace()).setVisible(false);
        OWLOntologyManager manager = model.getOWLOntologyManager();
        Path dir = Files.createTempDirectory(Path.of(System.getProperty("user.home")),"open-");
        Path turtle = Files.copy(Path.of("examples/weather.ttl"),dir.resolve("weather.ttl"));
        Path manchester = Files.writeString(dir.resolve("weather.omn"),
            Files.readString(Path.of("examples/weather.omn")).replace("example.org/weather","example.org/sky"));
        Path xml = dir.resolve("weather.rdf");
        // Each file has its own ontology IRI so all three can be opened in one workspace.
        for (Path file : List.of(turtle,manchester,xml)) {
            require(kit.handleLoadFrom(file.toUri()),"File > Open " + file);
            OWLOntology opened = model.getActiveOntology();
            require(manager.getOntologyDocumentIRI(opened).toURI().equals(file.toUri()),"active document");
            require(manager.getOntologyFormat(opened) instanceof ModalFormats.Format,"recognized modal syntax");
            Expressions names = new Expressions(opened);
            OWLClass forecastedStorm = names.getOWLClass("ForecastedStorm");
            OWLClassExpression possibleStorm = names.parse("possible Storm");
            require(opened.containsAxiom(model.getOWLDataFactory().getOWLSubClassOfAxiom(forecastedStorm,possibleStorm)),
                "modal subclass from " + file);
            require(model.getRendering(possibleStorm).equals("possible Storm"),"render after Open");
            if (file.equals(turtle)) {
                OWLReasoner reasoner = new ReasonerInfo.Factory().createReasoner(opened);
                try {
                    require(reasoner.getSuperClasses(forecastedStorm,true).containsEntity(names.getOWLClass("PossibleWeatherEvent")),
                        "packaged class hierarchy after Open");
                } finally { reasoner.dispose(); }
                StringDocumentTarget out = new StringDocumentTarget();
                manager.saveOntology(opened,new RDFXMLDocumentFormat(),out);
                Files.writeString(xml,out.toString().replace("example.org/weather","example.org/rain"));
            }
            model.save(opened);
            String saved = Files.readString(file);
            require(saved.contains(file.equals(manchester) ? "possible" : "possibilityOf")
                && !saved.contains("ModalOWLPossibilityMarker"),"Save in original format " + file);
            Set<OWLLogicalAxiom> axioms = opened.getLogicalAxioms();
            model.reload(opened);
            require(opened.getLogicalAxioms().equals(axioms),"Reload " + file);
        }
        Path catalog = Files.createDirectory(dir.resolve("imports"));
        Files.writeString(catalog.resolve("modal.ttl"),
            Files.readString(Path.of("examples/weather.ttl")).replace("https://example.org/weather","urn:test:imported"));
        Files.writeString(catalog.resolve("catalog-v001.xml"),
            "<catalog xmlns=\"urn:oasis:names:tc:entity:xmlns:xml:catalog\">"
            + "<uri name=\"urn:test:imported\" uri=\"modal.ttl\"/></catalog>");
        Path root = Files.writeString(catalog.resolve("root.ttl"),
            "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n"
            + "<urn:test:root> a owl:Ontology ; owl:imports <urn:test:imported> .\n");
        require(kit.handleLoadFrom(root.toUri()),"Open ordinary Turtle with a modal import");
        OWLOntology plain = model.getActiveOntology();
        require(!(manager.getOntologyFormat(plain) instanceof ModalFormats.Format),"standard Turtle format");
        require(plain.getDirectImports().stream().anyMatch(o -> o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE)),
            "catalog-mapped modal import");
        System.err.println("Standard Open, Save and Reload passed for Turtle, Manchester, RDF/XML and catalog imports.");
    }

    private static void exerciseEditors(OWLEditorKit kit) throws Exception {
        OWLModelManager model = kit.getOWLModelManager();
        require(model.getOWLExpressionCheckerFactory() instanceof ModalCheckerFactory,"editor-kit hook");
        OWLOntologyManager manager = model.getOWLOntologyManager();
        OWLDataFactory df = model.getOWLDataFactory();
        OWLOntology o = manager.createOntology(IRI.create("urn:test:ui"));
        model.setActiveOntology(o);
        ProtegeManager.getInstance().getEditorKitManager().addEditorKit(kit);
        OWLClass a = df.getOWLClass(IRI.create("urn:test:ui#A")), c = df.getOWLClass(IRI.create("urn:test:ui#C"));
        OWLObjectProperty marker = df.getOWLObjectProperty(Compiler.MODAL_ROLE);
        model.applyChanges(List.of(new AddAxiom(o,df.getOWLDeclarationAxiom(a)),new AddAxiom(o,df.getOWLDeclarationAxiom(c))));
        OWLClassExpression possibleC = df.getOWLObjectSomeValuesFrom(marker,c);
        require(!o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE),"first use of possible");

        OWLClassDescriptionFrame frame = new OWLClassDescriptionFrame(kit);
        frame.setRootObject(a);
        try {
            OWLSubClassAxiomFrameSection sub = section(frame,OWLSubClassAxiomFrameSection.class);
            OWLObjectEditor<OWLClassExpression> editor = sub.getEditor();
            ExpressionEditor<?> field = findField(editor.getEditorComponent());
            JTabbedPane tabs = (JTabbedPane)SwingUtilities.getAncestorOfClass(JTabbedPane.class,field);
            require(tabs.getTitleAt(tabs.getSelectedIndex()).equals("Class expression editor"),"native input tab");
            require(tabs.indexOfTab("Class hierarchy") >= 0 && tabs.indexOfTab("Modal Manchester") < 0,
                "built-in class editor tabs");
            field.setText("possible C");
            require(field.isWellFormed() && possibleC.equals(editor.getEditedObject()),"SubClass Of input");
            editor.getHandler().handleEditingFinished(editor.getEditedObjects());
            require(o.containsAxiom(df.getOWLSubClassOfAxiom(a,possibleC)),"SubClass Of commit");
            OWLEquivalentClassesAxiomFrameSection eq = section(frame,OWLEquivalentClassesAxiomFrameSection.class);
            OWLObjectEditor<OWLClassExpression> definition = eq.getEditor();
            findField(definition.getEditorComponent()).setText("possible (C and possible A)");
            OWLClassExpression rhs = df.getOWLObjectSomeValuesFrom(marker,
                df.getOWLObjectIntersectionOf(c,df.getOWLObjectSomeValuesFrom(marker,a)));
            require(rhs.equals(definition.getEditedObject()),"nested definition");
            definition.getHandler().handleEditingFinished(definition.getEditedObjects());
            require(o.containsAxiom(df.getOWLEquivalentClassesAxiom(a,rhs)),"Equivalent To commit");

            editor.setEditedObject(possibleC);
            require(field.getText().equals("possible C"),"reopen existing axiom: " + field.getText());
            field.setText("possible Missing");
            require(!field.isWellFormed(),"unknown operand accepted");
            try { field.createObject(); throw new AssertionError("invalid expression accepted"); }
            catch (OWLExpressionParserException e) {
                require(e.getStartIndex() == 9 && e.getEndIndex() == 16,"error offsets for original text: " + e.getStartIndex()+","+e.getEndIndex());
            }
            field.setText("possible");
            require(!field.isWellFormed(),"missing operand accepted");
        } finally { frame.dispose(); }

        OWLGeneralClassAxiomsFrame general = new OWLGeneralClassAxiomsFrame(kit,manager);
        general.setRootObject(o);
        try {
            OWLObjectEditor<OWLClassAxiom> editor = section(general,OWLGeneralClassAxiomsFrameSection.class).getEditor();
            ExpressionEditor<?> field = findField(editor.getEditorComponent());
            field.setText("possible A SubClassOf possible C");
            OWLSubClassOfAxiom gci = df.getOWLSubClassOfAxiom(df.getOWLObjectSomeValuesFrom(marker,a),possibleC);
            require(field.isWellFormed() && gci.equals(editor.getEditedObject()),"complete GCI");
            editor.getHandler().handleEditingFinished(editor.getEditedObjects());
            require(o.containsAxiom(gci),"GCI commit");
        } finally { general.dispose(); }
        OWLExpressionCheckerFactory checkers = model.getOWLExpressionCheckerFactory();
        require(checkers.getOWLClassExpressionSetChecker().createObject("A, possible C").equals(Set.of(a,possibleC)),"class expression list");
        require(checkers.getOWLClassExpressionChecker().createObject("A").equals(a),"ordinary syntax");
        require(model.getOWLObjectRenderer().render(possibleC).equals("possible C"),"uncached frame rendering");
        OWLClass later = df.getOWLClass(IRI.create("urn:test:ui#Later"));
        model.applyChange(new AddAxiom(o,df.getOWLSubClassOfAxiom(c,later)));
        OWLClassExpression possibleLater = df.getOWLObjectSomeValuesFrom(marker,later);
        require(checkers.getOWLClassExpressionChecker().createObject("possible Later").equals(possibleLater),"live ontology names");
        StringDocumentTarget saved = new StringDocumentTarget();
        manager.saveOntology(o,new TurtleDocumentFormat(),saved);
        OWLOntologyManager reader = OWLManager.createOWLOntologyManager();
        ModalFormats.install(reader);
        OWLOntology reopened = reader.loadOntologyFromOntologyDocument(new StringDocumentSource(saved.toString()));
        require(reopened.getLogicalAxioms().equals(o.getLogicalAxioms()),"UI-authored axioms on disk");
        OWLReasoner reasoner = new ReasonerInfo.Factory().createReasoner(reopened);
        try { require(reasoner.isConsistent() && reasoner.isEntailed(df.getOWLSubClassOfAxiom(a,possibleLater)),"edited ontology classification"); }
        finally { reasoner.dispose(); }
        reader.addAxiom(reopened,df.getOWLSubClassOfAxiom(a,df.getOWLObjectComplementOf(c)));
        OWLReasoner invalid = new ReasonerInfo.Factory().createReasoner(reopened);
        try { invalid.isConsistent(); throw new AssertionError("Negation accepted"); }
        catch (ProfileViolation e) { checkProfileDialog(kit,e); }
        finally { invalid.dispose(); }
        System.err.println("Stock SubClass Of, Equivalent To, and general class axiom editors passed.");
    }

    private static void checkProfileDialog(OWLEditorKit kit, ProfileViolation error) {
        // Inspect and close the native dialog in its modal event loop.
        List<String> messages = new ArrayList<>();
        SwingUtilities.invokeLater(() -> {
            for (java.awt.Window w : java.awt.Window.getWindows()) {
                if (!(w instanceof JDialog) || !w.isShowing()) continue;
                JDialog dialog = (JDialog)w;
                if (!"An error occurred during reasoning".equals(dialog.getTitle())) continue;
                try {
                    for (Component c : dialog.getContentPane().getComponents())
                        if (c instanceof JOptionPane) messages.add(((JOptionPane)c).getMessage().toString());
                } finally { dialog.dispose(); }
            }
        });
        new UIReasonerExceptionHandler(kit.getOWLWorkspace()).handle(error);
        require(messages.size() == 1 && messages.get(0).contains("Axiom: A SubClassOf not C")
            && messages.get(0).contains("Suggestion: Use DisjointClasses(A C)."),"profile dialog " + messages);
    }

    private static <S> S section(OWLFrame<?> frame, Class<S> type) {
        return frame.getFrameSections().stream().filter(type::isInstance).map(type::cast).findFirst().orElseThrow();
    }
    private static ExpressionEditor<?> findField(Component component) {
        if (component instanceof ExpressionEditor) return (ExpressionEditor<?>)component;
        if (component instanceof JTabbedPane) return findField(((JTabbedPane)component).getSelectedComponent());
        if (component instanceof Container) for (Component child : ((Container)component).getComponents()) {
            ExpressionEditor<?> field = findField(child);
            if (field != null) return field;
        }
        return null;
    }
}
