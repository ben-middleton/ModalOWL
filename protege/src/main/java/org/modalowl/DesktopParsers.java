package org.modalowl;

import java.lang.reflect.Field;
import java.util.*;
import org.semanticweb.owlapi.annotations.HasPriority;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.OWLParserFactory;

/**
 * Protégé 5.6.1 copies parsers from a fresh concurrent OWLAPI manager for Open,
 * and creates a fresh nonconcurrent manager for Reload. Its IO listeners run
 * after parsing. OWLAPI 4.5 caches service classes in its own OSGi class loader,
 * which cannot discover a provider in the editor plugin's META-INF/services.
 */
final class DesktopParsers implements AutoCloseable {
    // OWLAPI instantiates providers via public no-argument constructors. Run
    // before the stock RDF/XML parser (priority 0), which accepts unknown triples.
    @HasPriority(-3)
    public static final class Manchester extends ModalFormats.ParserFactory {
        public Manchester() { super(ModalFormats.Kind.MANCHESTER); }
    }
    @HasPriority(-2)
    public static final class Turtle extends ModalFormats.ParserFactory {
        public Turtle() { super(ModalFormats.Kind.TURTLE); }
    }
    @HasPriority(-1)
    public static final class RdfXml extends ModalFormats.ParserFactory {
        public RdfXml() { super(ModalFormats.Kind.RDFXML); }
    }

    private static final List<Class<?>> PROVIDERS = List.of(Manchester.class, Turtle.class, RdfXml.class);
    private static List<Map<Object,List<Class<?>>>> caches;
    private static int openKits;
    private boolean closed;

    @SuppressWarnings("unchecked")
    private static Map<Object,List<Class<?>>> providerCache(String name) throws ReflectiveOperationException {
        Field field = OWLManager.class.getDeclaredField(name);
        field.setAccessible(true);
        Object injector = field.get(null);
        Field types = injector.getClass().getDeclaredField("typesCache");
        types.setAccessible(true);
        Map<Object,List<Class<?>>> cache = (Map<Object,List<Class<?>>>) types.get(injector);
        if (!cache.containsKey(OWLParserFactory.class))
            throw new IllegalStateException("Missing OWLAPI parser providers in " + name);
        return cache;
    }

    private DesktopParsers() {}

    static synchronized DesktopParsers install() throws ReflectiveOperationException {
        if (openKits == 0) {
            // Populate both caches with the original services before extending them.
            OWLManager.createConcurrentOWLOntologyManager();
            OWLManager.createOWLOntologyManager();
            caches = List.of(providerCache("concurrentInjector"), providerCache("normalInjector"));
            for (Map<Object,List<Class<?>>> cache : caches) {
                cache.computeIfPresent(OWLParserFactory.class, (key, current) -> {
                    List<Class<?>> extended = new ArrayList<>(PROVIDERS);
                    extended.addAll(current);
                    return extended;
                });
            }
        }
        openKits++;
        return new DesktopParsers();
    }

    @Override public void close() {
        synchronized (DesktopParsers.class) {
            if (closed) return;
            closed = true;
            if (--openKits != 0) return;
            for (Map<Object,List<Class<?>>> cache : caches) {
                cache.computeIfPresent(OWLParserFactory.class, (key, current) -> {
                    List<Class<?>> remaining = new ArrayList<>(current);
                    remaining.removeAll(PROVIDERS);
                    return remaining;
                });
            }
            caches = null;
        }
    }
}
