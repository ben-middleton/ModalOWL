package org.modalowl;

import java.awt.Color;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Proxy;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import org.protege.editor.owl.model.*;
import org.protege.editor.owl.model.find.OWLEntityFinder;
import org.protege.editor.owl.model.hierarchy.*;
import org.protege.editor.owl.ui.clsdescriptioneditor.OWLExpressionCheckerFactory;
import org.protege.editor.owl.ui.renderer.OWLObjectRenderer;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.util.ShortFormProvider;

/** Protégé 5.6.1 has getters for its editor services but no public setters.
 * Keep the version-specific field access here, scoped to one editor kit. */
final class EditorSyntax implements AutoCloseable {
    private final OWLModelManager model;
    private final Field checkerField, rendererField, finderField;
    private final OWLExpressionCheckerFactory originalCheckers, checkers;
    private final OWLObjectRenderer originalRenderer, renderer;
    private final OWLEntityFinder originalFinder, finder;
    private final OWLObjectProperty marker;
    private final PropertyFilter asserted, inferred;
    private final Map<String,Color> keywordColors;
    private final Color connectiveColor;
    private final boolean addedPossible;

    EditorSyntax(OWLModelManager model, Map<String,Color> keywordColors) throws ReflectiveOperationException {
        this.model = model;
        marker = model.getOWLDataFactory().getOWLObjectProperty(Compiler.MODAL_ROLE);
        this.keywordColors = keywordColors;
        connectiveColor = keywordColors.get("not");
        checkerField = serviceField("owlExpressionCheckerFactory",OWLExpressionCheckerFactory.class);
        rendererField = serviceField("objectRenderer",OWLObjectRenderer.class);
        finderField = serviceField("entityFinder",OWLEntityFinder.class);
        originalCheckers = model.getOWLExpressionCheckerFactory();
        originalRenderer = model.getOWLObjectRenderer();
        originalFinder = model.getOWLEntityFinder();
        checkers = new ModalCheckerFactory(model,originalCheckers);
        renderer = this::render;
        finder = visibleMatches(originalFinder,marker);
        OWLHierarchyManager hierarchy = model.getOWLHierarchyManager();
        asserted = new PropertyFilter(hierarchy.getOWLObjectPropertyHierarchyProvider());
        inferred = new PropertyFilter(hierarchy.getInferredOWLObjectPropertyHierarchyProvider());
        // ExpressionEditor builds its bold keyword styles from the workspace palette.
        addedPossible = connectiveColor != null && keywordColors.putIfAbsent("possible",connectiveColor) == null;
        try {
            checkerField.set(model,checkers);
            rendererField.set(model,renderer);
            finderField.set(model,finder);
        } catch (IllegalAccessException e) { close(); throw e; }
    }

    // Find searches the entity index directly, bypassing the tree filter.
    // Delegate exact lookups (including parser lookups) and only filter matches.
    private static OWLEntityFinder visibleMatches(OWLEntityFinder delegate, OWLObjectProperty marker) {
        Class<OWLEntityFinder> type = OWLEntityFinder.class;
        return type.cast(Proxy.newProxyInstance(type.getClassLoader(),new Class<?>[]{type},(proxy,method,args) -> {
            String name = method.getName();
            if (name.equals("equals")) return proxy == args[0];
            Object result;
            try { result = method.invoke(delegate,args); }
            catch (InvocationTargetException e) { throw e.getCause(); }
            if (name.equals("getMatchingOWLObjectProperties") || name.equals("getMatchingOWLEntities")) {
                Set<?> matches = (Set<?>)result;
                if (matches.contains(marker)) {
                    Set<?> visible = new LinkedHashSet<>(matches);
                    visible.remove(marker);
                    return visible;
                }
            }
            return result;
        }));
    }

    // The Object Properties view replaces its filter at startup and whenever
    // "Show deprecated entities" changes. Keep its latest predicate on close.
    private static final class PropertyFilter implements OWLObjectHierarchyProviderListener<OWLObjectProperty> {
        private final OWLObjectHierarchyProvider<OWLObjectProperty> provider;
        private Predicate<OWLObjectProperty> viewFilter, combined;

        PropertyFilter(OWLObjectHierarchyProvider<OWLObjectProperty> provider) {
            this.provider = provider;
            provider.addListener(this);
            hierarchyChanged();
        }

        public void nodeChanged(OWLObjectProperty property) {}

        public void hierarchyChanged() {
            Predicate<OWLObjectProperty> current = provider.getFilter();
            if (current == combined) return; // setFilter also fires hierarchyChanged.
            viewFilter = current;
            combined = current.and(p -> !Compiler.MODAL_ROLE.equals(p.getIRI()));
            provider.setFilter(combined);
        }

        void close() {
            provider.removeListener(this);
            if (provider.getFilter() == combined) provider.setFilter(viewFilter);
        }
    }

    private static Field serviceField(String name, Class<?> type) throws NoSuchFieldException {
        Field field = OWLModelManagerImpl.class.getDeclaredField(name);
        if (!field.getType().equals(type) || !field.trySetAccessible())
            throw new IllegalStateException("Incompatible Protégé editor service: " + name);
        return field;
    }

    private String render(OWLObject object) {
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
        asserted.close();
        inferred.close();
        if (addedPossible) keywordColors.remove("possible",connectiveColor);
        if (checkerField.get(model) == checkers) checkerField.set(model,originalCheckers);
        if (rendererField.get(model) == renderer) rendererField.set(model,originalRenderer);
        if (finderField.get(model) == finder) finderField.set(model,originalFinder);
    }
}
