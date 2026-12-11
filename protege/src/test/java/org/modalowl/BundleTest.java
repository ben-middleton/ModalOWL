package org.modalowl;

import java.nio.file.*;
import java.util.*;
import org.osgi.framework.*;
import org.osgi.framework.launch.Framework;

/** Use isolated bundle class loaders and the same Felix distribution as Desktop.
 * The framework cache lives in the test runner's temporary directory. */
public final class BundleTest {
    public static void main(String[] args) {
        // Desktop starts AWT and background executors that outlive an editor kit.
        try { test(args); }
        catch (Throwable e) { e.printStackTrace(); System.exit(1); }
        System.exit(0);
    }
    private static void test(String[] args) throws Exception {
        Path home = Path.of(args[0]);
        Framework framework = new org.apache.felix.framework.FrameworkFactory().newFramework(Map.of(
            "org.osgi.framework.storage",args[1],"felix.service.urlhandlers","false",
            "org.osgi.framework.system.packages.extra","javax.xml.parsers,org.xml.sax,org.xml.sax.ext,org.xml.sax.helpers",
            "org.osgi.framework.bootdelegation","sun.*,com.sun.*,apple.*,com.apple.*"));
        framework.init();
        try {
            BundleContext context = framework.getBundleContext();
            try (DirectoryStream<Path> jars = Files.newDirectoryStream(home.resolve("bundles"),"*.jar")) {
                for (Path jar : jars) if (!jar.endsWith("org.apache.felix.main.jar"))
                    context.installBundle(jar.toUri().toString());
            }
            try (DirectoryStream<Path> jars = Files.newDirectoryStream(home.resolve("plugins"),"org.semanticweb.hermit*.jar")) {
                for (Path jar : jars) context.installBundle(jar.toUri().toString());
            }
            Bundle plugin = context.installBundle(Path.of(args[2]).toUri().toString());
            context.installBundle(Path.of(args[3]).toUri().toString());
            Class<?> cli = plugin.loadClass("org.modalowl.Cli");
            Thread.currentThread().setContextClassLoader(cli.getClassLoader());
            for (String entry : List.of("ReasonerInfo","FormatHook"))
                plugin.loadClass("org.modalowl."+entry).getConstructor().newInstance();
            framework.start();
            Map<String,Bundle> bundles = new HashMap<>();
            for (Bundle bundle : context.getBundles()) bundles.put(bundle.getSymbolicName(),bundle);
            for (String name : List.of("org.protege.common","org.eclipse.equinox.common","org.eclipse.equinox.supplement",
                    "org.eclipse.equinox.registry"))
                bundles.get(name).start();
            boolean ui = args[4].equals("ui");
            Bundle core = bundles.get("org.protege.editor.core.application");
            if (ui) core.start();
            bundles.get("org.protege.editor.owl").start();
            plugin.start();
            Class<?> utilities = plugin.loadClass("org.protege.editor.core.plugin.PluginUtilities");
            utilities.getMethod("initialise",BundleContext.class).invoke(utilities.getMethod("getInstance").invoke(null),
                ui ? core.getBundleContext() : context);
            plugin.loadClass("org.modalowl.EditorUITest").getMethod(ui ? "run" : "headless").invoke(null);
            cli.getMethod("main",String[].class).invoke(null,
                (Object)new String[]{"subclass","examples/weather.ttl","ForecastedStorm","possible WeatherEvent"});
        } finally {
            framework.stop();
            framework.waitForStop(10000);
        }
    }
}
