package org.modalowl;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.regex.Pattern;
import java.util.*;
import org.semanticweb.owlapi.annotations.HasPriority;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.io.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.manchestersyntax.parser.ManchesterOWLSyntaxOntologyParser;
import org.semanticweb.owlapi.manchestersyntax.renderer.ManchesterSyntaxStorer;
import org.semanticweb.owlapi.rdf.turtle.parser.TurtleOntologyParser;
import org.semanticweb.owlapi.rdf.rdfxml.renderer.RDFXMLStorer;
import org.semanticweb.owlapi.util.*;

final class ModalFormats {
    enum Kind { MANCHESTER, TURTLE, RDFXML }
    static final class Format extends PrefixDocumentFormatImpl {
        final Kind kind;
        Format(Kind kind) { this.kind = kind; }
        public String getKey() { return "Modal OWL " + kind; }
    }
    static final class FormatFactory extends OWLDocumentFormatFactoryImpl {
        final Kind kind;
        FormatFactory(Kind k) {
            super(Collections.singletonList(k == Kind.RDFXML ? "application/rdf+xml" :
                k == Kind.TURTLE ? "text/turtle" : "text/owl-manchester"),true,new Format(k).getKey());
            kind = k;
        }
        public OWLDocumentFormat createFormat() { return new Format(kind); }
    }
    @HasPriority(0)
    static class ParserFactory extends OWLParserFactoryImpl {
        final Kind kind;
        ParserFactory(Kind k) { super(new FormatFactory(k)); kind = k; }
        public OWLParser createParser() { return new Parser(kind); }
    }
    @HasPriority(0)
    static final class StorerFactory extends OWLStorerFactoryImpl {
        final Kind kind;
        StorerFactory(Kind k) { super(new FormatFactory(k)); kind = k; }
        public OWLStorer createStorer() { return new Storer(kind); }
    }

    static void install(OWLOntologyManager manager) {
        // A second editor kit may already have inherited the desktop parsers.
        EnumSet<Kind> installed = EnumSet.noneOf(Kind.class);
        for (OWLParserFactory factory : manager.getOntologyParsers())
            if (factory instanceof ParserFactory) installed.add(((ParserFactory)factory).kind);
        for (Kind k : Kind.values()) {
            if (!installed.contains(k)) manager.getOntologyParsers().add(new ParserFactory(k));
            manager.getOntologyStorers().add(new StorerFactory(k));
        }
    }

    private static final class Parser extends AbstractOWLParser {
        final Kind kind;
        Parser(Kind kind) { this.kind = kind; }
        public OWLDocumentFormatFactory getSupportedFormat() { return new FormatFactory(kind); }

        public OWLDocumentFormat parse(OWLOntologyDocumentSource src, OWLOntology o,
                OWLOntologyLoaderConfiguration config) throws IOException {
            IRI base = src.getDocumentIRI();
            Format format = new Format(kind);
            boolean explicit = src.getFormat() instanceof Format;
            List<IRI> headers = new ArrayList<>();
            String text;
            OWLParser parser;
            if (kind == Kind.MANCHESTER) {
                String original;
                try (Reader reader = src.isReaderAvailable() ? src.getReader() :
                        new InputStreamReader(stream(src,config),StandardCharsets.UTF_8)) {
                    StringWriter raw = new StringWriter();
                    reader.transferTo(raw);
                    original = raw.toString();
                }
                if (!HEADER.matcher(original).lookingAt()) throw new OWLParserException("Expected a Manchester ontology");
                text = Manchester.read(original);
                boolean modal = !text.equals(original);
                text = Manchester.expandHeaders(text,headers);
                if (!modal && !explicit && headers.isEmpty()) throw new OWLParserException("No modal Manchester operators");
                if (modal) text += "\nObjectProperty: " + Manchester.ROLE + "\n";
                parser = new ManchesterOWLSyntaxOntologyParser();
            } else {
                ModalRdf rdf = new ModalRdf();
                try {
                    if (src.isReaderAvailable() && !src.isInputStreamAvailable()) {
                        try (Reader in = src.getReader()) { rdf.parser(kind == Kind.RDFXML).parse(in,base.toString()); }
                    } else {
                        try (InputStream in = stream(src,config)) { rdf.parser(kind == Kind.RDFXML).parse(in,base.toString()); }
                    }
                } catch (org.eclipse.rdf4j.rio.RDFParseException e) { throw new OWLParserException(e); }
                if (!rdf.decode() && !explicit) throw new OWLParserException("No modal RDF operators");
                StringWriter raw = new StringWriter();
                rdf.write(raw,false);
                text = raw.toString();
                parser = new TurtleOntologyParser();
            }
            // Once this syntax is recognized, report errors instead of allowing
            // an ordinary parser to retry and discard the modal constructor.
            try {
                OWLDocumentFormat parsed = parser.parse(new StringDocumentSource(text,base),o,config);
                if (!headers.isEmpty()) Manchester.restoreHeaders(o,headers);
                OWLOntologyLoaderMetaData meta = parsed.getOntologyLoaderMetaData();
                if (meta instanceof RDFParserMetaData && !((RDFParserMetaData)meta).getUnparsedTriples().isEmpty())
                    throw new OWLRuntimeException("Unparsed modal RDF triples: " + ((RDFParserMetaData)meta).getUnparsedTriples());
                if (parsed.isPrefixOWLOntologyFormat()) format.copyPrefixesFrom(parsed.asPrefixOWLOntologyFormat());
                return format;
            } catch (OWLParserException e) { throw new OWLRuntimeException("Invalid modal ontology at " + base,e); }
        }

        private static final Pattern HEADER = Pattern.compile("\\s*(?:#[^\\n]*\\n\\s*)*(?:Prefix|Ontology|Class):");
        private InputStream stream(OWLOntologyDocumentSource src, OWLOntologyLoaderConfiguration config) throws IOException {
            return src.isInputStreamAvailable() ? src.getInputStream() : getInputStream(src.getDocumentIRI(),config,"*/*");
        }
    }

    private static final class Storer extends AbstractOWLStorer {
        final Kind kind;
        Storer(Kind kind) { this.kind = kind; }
        private AbstractOWLStorer standard() {
            switch (kind) {
                case MANCHESTER: return new ManchesterSyntaxStorer();
                case TURTLE: return new org.semanticweb.owlapi.rdf.turtle.renderer.TurtleStorer();
                default: return new RDFXMLStorer();
            }
        }
        public boolean canStoreOntology(OWLDocumentFormat f) {
            return f instanceof Format ? ((Format)f).kind == kind : standard().canStoreOntology(f);
        }

        protected void storeOntology(OWLOntology o, Writer out, OWLDocumentFormat format)
                throws OWLOntologyStorageException {
            if (!(format instanceof Format) && !o.containsObjectPropertyInSignature(Compiler.MODAL_ROLE)
                    && !(kind == Kind.MANCHESTER && !o.getGeneralClassAxioms().isEmpty())) {
                standard().storeOntology(o,new WriterDocumentTarget(out),format);
                return;
            }
            PrefixDocumentFormat f = format.asPrefixOWLOntologyFormat();
            StringDocumentTarget target = new StringDocumentTarget();
            try {
                if (kind == Kind.MANCHESTER) {
                    ManchesterSyntaxDocumentFormat mf = new ManchesterSyntaxDocumentFormat();
                    mf.copyPrefixesFrom(f);
                    mf.setPrefix("owl:", Datatypes.OWL);
                    new ManchesterSyntaxStorer().storeOntology(o,target,mf);
                    Set<String> names = new HashSet<>();
                    names.add(Manchester.ROLE);
                    mf.getPrefixName2PrefixMap().forEach((p,ns) -> {
                        String iri = Compiler.MODAL_ROLE.toString();
                        if (iri.startsWith(ns)) names.add(p + iri.substring(ns.length()));
                    });
                    out.write(Manchester.write(target.toString(),names));
                    out.write(Manchester.generalInclusions(o,mf));
                } else {
                    RDFXMLDocumentFormat rf = new RDFXMLDocumentFormat();
                    rf.copyPrefixesFrom(f);
                    new RDFXMLStorer().storeOntology(o,target,rf);
                    ModalRdf rdf = new ModalRdf();
                    rdf.parser(true).parse(new StringReader(target.toString()),
                        o.getOWLOntologyManager().getOntologyDocumentIRI(o).toString());
                    rdf.encode();
                    rdf.write(out,kind == Kind.RDFXML);
                }
                out.flush();
            } catch (IOException e) { throw new OWLOntologyStorageException(e); }
        }
    }
}
