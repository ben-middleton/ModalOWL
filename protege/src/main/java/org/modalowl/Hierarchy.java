package org.modalowl;

import java.io.*;
import java.util.*;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.ReasonerInternalException;
import org.semanticweb.owlapi.reasoner.impl.*;

/** The native classifier emits positive inclusions only. Keep both directions
 * indexed for the frequent parent and child lookups in the Protégé tree. */
final class Hierarchy {
    private static final class Row {
        private int[] entries = new int[4];
        private BitSet bits;
        private int size;

        void add(int id, int width) {
            if (bits == null && size == entries.length) {
                // At this density a bitmap takes less space than an int per edge.
                if (size >= width / Integer.SIZE) {
                    bits = new BitSet(width);
                    for (int entry : entries) bits.set(entry);
                    entries = null;
                } else {
                    entries = Arrays.copyOf(entries,size * 2);
                }
            }
            if (bits == null) entries[size] = id;
            else bits.set(id);
            size++;
        }

        void finish() {
            if (bits == null) Arrays.sort(entries,0,size);
        }

        boolean contains(int id) {
            return bits != null ? bits.get(id) : Arrays.binarySearch(entries,0,size,id) >= 0;
        }

        IntStream stream() {
            return bits != null ? bits.stream() : Arrays.stream(entries,0,size);
        }

        void removeFrom(BitSet candidates) {
            if (bits != null) candidates.andNot(bits);
            else for (int i = 0; i < size; i++) candidates.clear(entries[i]);
        }
    }

    private final Map<OWLClassExpression,Integer> index = new HashMap<>();
    private final List<OWLClass> names;
    private final Row[] above, below;
    private final int[] representative;
    private final List<Set<OWLClass>> members = new ArrayList<>();

    Hierarchy(List<OWLClassExpression> terms, List<OWLClass> names, int[] ids, BufferedReader input) throws IOException {
        this.names = names;
        int n = terms.size();
        above = new Row[n];
        below = new Row[n];
        representative = new int[n];
        int[] positions = new int[Arrays.stream(ids).max().orElseThrow() + 1];
        Arrays.fill(positions,-1);
        for (int i = 0; i < n; i++) {
            index.put(terms.get(i),i);
            positions[ids[i]] = i;
            above[i] = new Row();
            below[i] = new Row();
        }
        for (int i = 0; i < n; i++) {
            String row = input.readLine();
            if (row == null) throw new ReasonerInternalException("Missing native hierarchy row");
            if (row.equals("*")) {
                for (int j = 0; j < n; j++) add(i,j);
            } else {
                int previous = -1;
                for (int start = 0; start < row.length();) {
                    int end = row.indexOf(' ',start);
                    if (end < 0) end = row.length();
                    int id = Integer.parseInt(row,start,end,10);
                    if (id <= previous || id >= positions.length || positions[id] < 0)
                        throw new ReasonerInternalException("Unexpected native superclass ID " + id);
                    add(i,positions[id]);
                    previous = id;
                    start = end + 1;
                }
            }
            above[i].finish();
            if (!above[i].contains(i)) throw new ReasonerInternalException("Missing reflexive inclusion");
        }
        // In a preorder, comparable terms with equally many superclasses are
        // equivalent. Named classes precede the optional anonymous query.
        for (int i = 0; i < n; i++) {
            below[i].finish();
            int size = above[i].size;
            int group = above[i].stream().filter(j -> above[j].size == size).min().orElseThrow();
            representative[i] = group;
            members.add(new LinkedHashSet<>());
            if (i < names.size()) members.get(group).add(names.get(i));
        }
    }

    private void add(int sub, int sup) {
        above[sub].add(sup,above.length);
        below[sup].add(sub,above.length);
    }

    boolean contains(OWLClassExpression term) { return index.containsKey(term); }

    boolean le(OWLClassExpression a, OWLClassExpression b) {
        return above[index.get(a)].contains(index.get(b));
    }

    // The CLI needs sorted inclusions, including equivalences. Rows already
    // follow the order of the named classes in the request.
    Stream<OWLClass> superclasses(OWLClass c) {
        return above[index.get(c)].stream().filter(i -> i < names.size()).mapToObj(names::get);
    }

    OWLClassNode equivalents(OWLClassExpression term) {
        return new OWLClassNode(members.get(representative[index.get(term)]));
    }

    OWLClassNodeSet relatives(OWLClassExpression term, boolean subclasses, boolean direct) {
        Row[] direction = subclasses ? below : above;
        int id = index.get(term);
        IntStream groups = direction[id].stream()
            .filter(i -> representative[i] == i && i != representative[id] && !members.get(i).isEmpty());
        return nodes(groups,direction,direct);
    }

    // Group actual types by necessary equivalence. A direct type has no
    // strictly more specific named class among this individual's types.
    OWLClassNodeSet types(Collection<OWLClass> classes, boolean direct) {
        IntStream groups = classes.stream().mapToInt(c -> representative[index.get(c)]).distinct();
        return nodes(groups,above,direct);
    }

    private OWLClassNodeSet nodes(IntStream groups, Row[] direction, boolean direct) {
        if (direct) {
            // A closer relative subsumes every more distant candidate on that
            // branch. Process the largest closures first so each branch is cut once.
            BitSet selected = new BitSet();
            groups.forEach(selected::set);
            Integer[] ordered = selected.stream().boxed().toArray(Integer[]::new);
            Arrays.sort(ordered,Comparator.comparingInt(i -> -direction[i].size));
            for (int candidate : ordered) {
                if (selected.get(candidate)) {
                    direction[candidate].removeFrom(selected);
                    selected.set(candidate);
                }
            }
            groups = selected.stream();
        }
        OWLClassNodeSet result = new OWLClassNodeSet();
        groups.forEach(i -> result.addNode(new OWLClassNode(members.get(i))));
        return result;
    }
}
