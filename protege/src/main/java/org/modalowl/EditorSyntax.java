package org.modalowl;

import java.awt.Color;
import java.lang.reflect.Field;
import java.util.Map;
import org.protege.editor.owl.model.*;
import org.protege.editor.owl.ui.clsdescriptioneditor.OWLExpressionCheckerFactory;
import org.protege.editor.owl.ui.renderer.OWLObjectRenderer;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.ShortFormProvider;

/** Protégé 5.6.1 has getters for its editor services but no public setters.
 * Keep the version-specific field access here, scoped to one editor kit. */
final class EditorSyntax implements AutoCloseable {
    private final OWLModelManager model;
    private final Field checkerField, rendererField;
    private final OWLExpressionCheckerFactory originalCheckers, checkers;
    private final OWLObjectRenderer originalRenderer, renderer;
    private final Map<String,Color> keywordColors;
    private final Color connectiveColor;
    private final boolean addedPossible;

    EditorSyntax(OWLModelManager model, Map<String,Color> keywordColors) throws ReflectiveOperationException {
        this.model = model;
        this.keywordColors = keywordColors;
        connectiveColor = keywordColors.get("not");
        checkerField = serviceField("owlExpressionCheckerFactory",OWLExpressionCheckerFactory.class);
        rendererField = serviceField("objectRenderer",OWLObjectRenderer.class);
        originalCheckers = model.getOWLExpressionCheckerFactory();
        originalRenderer = model.getOWLObjectRenderer();
        checkers = new ModalCheckerFactory(model,originalCheckers);
        renderer = this::render;
        checkerField.set(model,checkers);
        try { rendererField.set(model,renderer); }
        catch (IllegalAccessException e) { checkerField.set(model,originalCheckers); throw e; }
        // ExpressionEditor builds its bold keyword styles from the workspace palette.
        addedPossible = connectiveColor != null && keywordColors.putIfAbsent("possible",connectiveColor) == null;
    }

    private static Field serviceField(String name, Class<?> type) throws NoSuchFieldException {
        Field field = OWLModelManagerImpl.class.getDeclaredField(name);
        if (!field.getType().equals(type) || !field.trySetAccessible())
            throw new IllegalStateException("Incompatible Protégé editor service: " + name);
        return field;
    }

    private String render(OWLObject object) {
        OWLObjectProperty marker = model.getOWLDataFactory().getOWLObjectProperty(Compiler.MODAL_ROLE);
        if (object instanceof OWLOntology || object instanceof OWLEntity ||
                !object.getObjectPropertiesInSignature().contains(marker)) return originalRenderer.render(object);
        ShortFormProvider names = new ShortFormProvider() {
            public String getShortForm(OWLEntity entity) {
                String name = model.getRendering(entity);
                return name.equals("possible") ? "'possible'" : name;
            }
            public void dispose() {}
        };
        return Manchester.render(object,names);
    }

    public void close() throws IllegalAccessException {
        if (addedPossible) keywordColors.remove("possible",connectiveColor);
        if (checkerField.get(model) == checkers) checkerField.set(model,originalCheckers);
        if (rendererField.get(model) == renderer) rendererField.set(model,originalRenderer);
    }
}
