package org.modalowl;

import java.util.*;
import org.semanticweb.HermiT.datatypes.DatatypeRegistry;
import org.semanticweb.HermiT.datatypes.ValueSpaceSubset;
import org.semanticweb.HermiT.model.DatatypeRestriction;
import org.semanticweb.owlapi.model.*;

/** Finite exact-type partition from ModalEL.Logic. The OWL datatype library
 * decodes concrete literals; anonymous witnesses use a mask and an optional singleton. */
final class Datatypes {
    static final String XSD = "http://www.w3.org/2001/XMLSchema#";
    static final String RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
    static final String OWL = "http://www.w3.org/2002/07/owl#";
    static final String LITERAL = "http://www.w3.org/2000/01/rdf-schema#Literal";
    static final String[][] FAMILIES = {
        {XSD+"nonNegativeInteger", XSD+"integer", XSD+"decimal", OWL+"rational", OWL+"real"},
        {XSD+"NCName", XSD+"Name", XSD+"NMTOKEN", XSD+"token", XSD+"normalizedString", XSD+"string", RDF+"PlainLiteral"},
        {XSD+"dateTimeStamp", XSD+"dateTime"}, {XSD+"hexBinary"}, {XSD+"base64Binary"}, {XSD+"anyURI"}, {RDF+"XMLLiteral"}
    };
    static final int ALL = (1 << 19) - 1;
    static final class Range {
        final int mask, value;
        Range(int mask, int value) { this.mask = mask; this.value = value; }
        Range meet(Range other) {
            boolean clash = value >= 0 && other.value >= 0 && value != other.value;
            return new Range(clash ? 0 : mask & other.mask, value >= 0 ? value : other.value);
        }
        public String toString() { return mask + " " + (value < 0 ? "-" : value); }
    }

    private final Map<String, Range> primitives = new HashMap<>();
    private final Map<Object,Integer> values = new HashMap<>();
    private final Map<OWLDatatype,OWLDataRange> definitions = new HashMap<>();
    private final Map<OWLDataRange,Range> cache = new HashMap<>();
    private final Set<OWLDataRange> busy = new HashSet<>();
    private final Map<String,ValueSpaceSubset> spaces = new HashMap<>();

    Datatypes() {
        int bit = 1;
        for (String[] family : FAMILIES) {
            int mask = 0;
            for (String type : family) {
                mask |= bit;
                primitives.put(type, new Range(mask,-1));
                bit <<= 1;
            }
        }
        primitives.put(LITERAL, new Range(ALL,-1));
    }

    void define(OWLDatatypeDefinitionAxiom a) {
        if (definitions.putIfAbsent(a.getDatatype(),a.getDataRange()) != null)
            throw ProfileViolation.invalid(a,"This datatype has multiple definitions."
                + "\nSuggestion: Keep one definition for this datatype across the ontology and its imports.");
    }

    boolean isDefined(Object r) { return definitions.containsKey(r); }

    Range range(OWLDataRange r) {
        if (cache.containsKey(r)) return cache.get(r);
        if (!busy.add(r)) throw new IllegalArgumentException("Cyclic datatype definition: " + r);
        try {
            Range out;
            if (r instanceof OWLDatatype) {
                out = primitives.get(((OWLDatatype) r).getIRI().toString());
                if (out == null && definitions.containsKey(r)) out = range(definitions.get(r));
            } else if (r instanceof OWLDataOneOf && ((OWLDataOneOf) r).getValues().size() == 1) {
                out = literal(((OWLDataOneOf) r).getValues().iterator().next());
            } else if (r instanceof OWLDataIntersectionOf) {
                out = new Range(ALL,-1);
                for (OWLDataRange operand : ((OWLDataIntersectionOf) r).getOperands())
                    out = out.meet(range(operand));
            } else out = null;
            if (out == null) throw new IllegalArgumentException("Outside the EL data ranges: " + r);
            cache.put(r,out);
            return out;
        } finally { busy.remove(r); }
    }

    private Range literal(OWLLiteral lit) {
        String type = lit.getDatatype().getIRI().toString();
        String lexical = lit.getLiteral();
        if (lit.hasLang() || lit.isRDFPlainLiteral()) {
            type = RDF+"PlainLiteral";
            lexical += "@" + lit.getLang().toLowerCase(Locale.ROOT);
        }
        if (!primitives.containsKey(type)) throw new IllegalArgumentException("Outside the EL datatypes: " + lit);
        Object value = DatatypeRegistry.parseLiteral(lexical,type);
        // Within the literal's family the first matching primitive is its exact type.
        int bit = 1;
        for (String[] family : FAMILIES) {
            boolean member = Arrays.asList(family).contains(type);
            for (String t : family) {
                if (member && spaces.computeIfAbsent(t, k -> DatatypeRegistry.createValueSpaceSubset(
                        DatatypeRestriction.create(k,DatatypeRestriction.NO_FACET_URIs,
                            DatatypeRestriction.NO_FACET_VALUES))).containsDataValue(value))
                    return new Range(bit,values.computeIfAbsent(value, k -> values.size()));
                bit <<= 1;
            }
        }
        throw new IllegalArgumentException("Invalid typed literal: " + lit);
    }
}
