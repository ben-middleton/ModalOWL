package org.modalowl;

import java.io.*;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import org.semanticweb.owlapi.reasoner.impl.*;

/** Sparse rows from a single saturation at the evaluation world. Singleton
 * labels encode equality, including identifications forced by modal keys. */
final class ActualTypes {
    private final Compiler compiler;
    private final Map<OWLNamedIndividual,Set<Integer>> rows = new LinkedHashMap<>();
    private final Map<Integer,OWLNamedIndividual> names = new HashMap<>();
    private final Map<Integer,OWLClass> classes = new HashMap<>();

    ActualTypes(Compiler c, Collection<OWLNamedIndividual> subjects, Collection<OWLClass> vocabulary,
                BufferedReader input) throws IOException {
        compiler = c;
        for (OWLClass cls : vocabulary) classes.put(c.expr(cls),cls);
        for (OWLNamedIndividual a : subjects) {
            int id = c.nominal(a);
            names.put(id,a);
            String line = input.readLine();
            if (line == null || line.equals("*")) throw new ReasonerInternalException("Missing actual types");
            Set<Integer> types = new HashSet<>();
            for (String item : line.split(" ")) types.add(Integer.parseInt(item));
            if (!types.contains(0) || !types.contains(id) || types.contains(1))
                throw new ReasonerInternalException("Invalid actual types for " + a);
            rows.put(a,types);
        }
    }

    boolean knows(OWLClassExpression c) { return compiler.contains(c); }

    boolean includes(OWLNamedIndividual a, OWLClassExpression c) {
        return rows.get(a).contains(compiler.expr(c));
    }

    Set<OWLClass> types(OWLNamedIndividual a) {
        Set<OWLClass> result = new LinkedHashSet<>();
        for (int id : rows.get(a)) {
            OWLClass cls = classes.get(id);
            if (cls != null) result.add(cls);
        }
        return result;
    }

    OWLNamedIndividualNode same(OWLNamedIndividual a) {
        Set<OWLNamedIndividual> aliases = new LinkedHashSet<>();
        for (int id : rows.get(a)) {
            OWLNamedIndividual name = names.get(id);
            if (name != null) aliases.add(name);
        }
        return new OWLNamedIndividualNode(aliases);
    }

    OWLNamedIndividualNodeSet instances(OWLClassExpression c, Set<OWLClass> stricter, IndividualNodeSetPolicy policy) {
        int target = compiler.expr(c);
        Set<OWLNamedIndividual> seen = new HashSet<>();
        OWLNamedIndividualNodeSet result = new OWLNamedIndividualNodeSet();
        for (Map.Entry<OWLNamedIndividual,Set<Integer>> row : rows.entrySet()) {
            OWLNamedIndividual a = row.getKey();
            if (seen.contains(a) || !row.getValue().contains(target)) continue;
            if (!stricter.isEmpty() && !Collections.disjoint(types(a),stricter)) continue;
            OWLNamedIndividualNode node = policy == IndividualNodeSetPolicy.BY_SAME_AS
                ? same(a) : new OWLNamedIndividualNode(a);
            seen.addAll(node.getEntities());
            result.addNode(node);
        }
        return result;
    }
}
