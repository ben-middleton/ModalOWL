package org.modalowl;

import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.TimeUnit;
import org.semanticweb.owlapi.reasoner.*;

final class NativeEngine {
    private static Path installed;
    private volatile Process running;
    private volatile boolean cancelled;

    private static synchronized Path executable() throws IOException {
        if (installed != null) return installed;
        String system = System.getProperty("os.name").toLowerCase(Locale.ROOT);
        String os = system.contains("mac") ? "macos" : system.contains("win") ? "windows" : "linux";
        String arch = System.getProperty("os.arch").replace("amd64","x86_64").replace("arm64","aarch64");
        String bin = os.equals("windows") ? "modalowl.exe" : "modalowl";
        String resource = "/native/" + os + "/" + bin;
        try (InputStream in = NativeEngine.class.getResourceAsStream(resource)) {
            if (in == null) throw new IOException("Build the Modal OWL bundle for " + os + "-" + arch);
            Path dir = Files.createTempDirectory("modalowl-engine-");
            dir.toFile().deleteOnExit();
            Path path = dir.resolve(bin);
            Files.copy(in,path);
            path.toFile().deleteOnExit();
            if (!path.toFile().setExecutable(true,true)) throw new IOException("Cannot execute " + path);
            installed = path;
            return path;
        }
    }

    void interrupt() {
        cancelled = true;
        Process p = running;
        if (p != null) p.destroyForcibly();
    }

    void begin() { cancelled = false; }

    interface ResultReader<T> {
        T read(BufferedReader reader) throws IOException;
    }

    <T> T evaluate(String program, long timeout, ResultReader<T> result) {
        if (cancelled) throw new ReasonerInterruptedException();
        try {
            Path input = Files.createTempFile("modalowl-", ".el");
            try {
                Path output = Files.createTempFile("modalowl-", ".result");
                try {
                    Files.writeString(input,program);
                    Process p = new ProcessBuilder(executable().toString()).redirectInput(input.toFile())
                        .redirectErrorStream(true).redirectOutput(output.toFile()).start();
                    running = p;
                    try {
                        if (cancelled) throw new ReasonerInterruptedException();
                        if (!p.waitFor(timeout,TimeUnit.MILLISECONDS)) throw new TimeOutException();
                        if (cancelled) throw new ReasonerInterruptedException();
                        if (p.exitValue() != 0) throw new ReasonerInternalException(Files.readString(output));
                        try (BufferedReader reader = Files.newBufferedReader(output)) {
                            T value = result.read(reader);
                            if (reader.readLine() != null) throw new ReasonerInternalException("Unexpected extra native results");
                            if (cancelled) throw new ReasonerInterruptedException();
                            return value;
                        }
                    } finally { p.destroyForcibly(); running = null; }
                } finally { Files.deleteIfExists(output); }
            } finally { Files.deleteIfExists(input); }
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new ReasonerInterruptedException(e);
        } catch (IOException e) { throw new ReasonerInternalException(e); }
    }
}
