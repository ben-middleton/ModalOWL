//! Incremental completion of a pointed ordinary EL test. A witness of (r some C)
//! represents copies with the same filler and incoming role. Only a nominal
//! can force these copies to coincide. The EL chain-range condition ensures
//! complex edges cannot give a context-specific range to a shared witness.
use super::*;
use crate::rules::Rules;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Neighbors = BTreeMap<(Id, Id), BTreeSet<Id>>;
type Values = BTreeSet<(Id, Id)>;

#[derive(Clone, Copy)]
pub(crate) struct Fact {
    pub node: Id,
    pub concept: Id,
    // Supplied by an actual role edge or an accessible world.
    pub witnessed: bool,
}

#[derive(Default)]
pub(crate) struct World {
    // Node 0 is the point. Node c+1 denotes a named object or witness template.
    // Only merged nodes need a parent, even for very large vocabularies.
    parent: BTreeMap<Id, Id>,
    pub labels: BTreeMap<Id, BTreeSet<Id>>,
    facts: VecDeque<Fact>,
    pub proxies: Vec<Fact>,
    edges: VecDeque<(Id, Id, Id, bool)>,
    outgoing: Neighbors,
    incoming: Neighbors,
    direct: BTreeMap<(Id, Id), Vec<Id>>,
    loops: BTreeSet<(Id, Id)>,
    conjunctions: BTreeMap<(Id, Id), usize>,
    universal: BTreeSet<Id>,
    dirty_data: BTreeSet<Id>,
    concrete: BTreeMap<Id, Values>,
    merges: Vec<(Id, Id)>,
    clash: bool,
}

impl World {
    pub fn new(names: &[Id], seed: Id, tag: Option<Id>) -> Self {
        let mut w = Self::default();
        w.mark(0, TOP);
        w.mark(0, seed);
        if let Some(a) = tag {
            w.mark(0, a);
        }
        for &a in names {
            w.mark(a + 1, TOP);
            w.mark(a + 1, a);
        }
        w
    }

    pub fn representative(&self, mut x: Id) -> Id {
        while let Some(&p) = self.parent.get(&x) {
            x = p;
        }
        x
    }

    fn mark(&mut self, x: Id, c: Id) {
        self.enqueue(x, c, false);
    }

    pub fn enqueue(&mut self, x: Id, c: Id, witnessed: bool) -> bool {
        let x = self.representative(x);
        if self.labels.entry(x).or_default().insert(c) {
            self.facts.push_back(Fact {
                node: x,
                concept: c,
                witnessed,
            });
            self.clash |= c == BOTTOM;
            true
        } else {
            false
        }
    }

    fn edge(&mut self, x: Id, r: Id, y: Id) {
        self.insert_edge(x, r, y, true);
    }

    fn insert_edge(&mut self, x: Id, r: Id, y: Id, direct: bool) {
        if self.outgoing.entry((x, r)).or_default().insert(y) {
            self.incoming.entry((y, r)).or_default().insert(x);
            self.edges.push_back((x, r, y, direct));
            self.clash |= r == EMPTY;
        }
    }

    // A projected cycle through a shared witness is not a genuine self edge.
    fn real_loop(&mut self, rules: &Rules, x: Id, r: Id) {
        let mut todo = vec![r];
        while let Some(role) = todo.pop() {
            if self.loops.insert((x, role)) {
                self.edge(x, role, x);
                if let Some(index) = rules.roles.get(&role) {
                    for &c in &index.self_concepts {
                        self.mark(x, c);
                    }
                    todo.extend(&index.supers);
                }
            }
        }
    }

    fn add_node(&mut self, rules: &Rules, x: Id) {
        for &role in &rules.reflexive {
            self.real_loop(rules, x, role);
        }
        // Universal existentials only need one observation per filler. Materialize
        // the complete relation only when it is itself a premise in a role chain.
        if let Some(role) = rules.roles.get(&UNIVERSAL) {
            for &c in &role.ranges {
                self.mark(x, c);
            }
            for &c in &role.self_concepts {
                self.mark(x, c);
            }
            for c in self.universal.iter().copied().collect::<Vec<_>>() {
                self.enqueue(x, c, true);
            }
            if !role.paths.is_empty() || !role.supers.is_empty() {
                self.real_loop(rules, x, UNIVERSAL);
                for y in self.labels.keys().copied().collect::<Vec<_>>() {
                    self.edge(x, UNIVERSAL, y);
                    self.edge(y, UNIVERSAL, x);
                }
            }
        }
    }

    fn fact(&mut self, rules: &Rules, fact: Fact) {
        let x = fact.node;
        let c = fact.concept;
        let concepts = &rules.source.concepts;
        for &d in &rules.implies[c] {
            self.mark(x, d);
        }
        for &and in &rules.conjunctions[c] {
            if self.labels[&x].contains(&and) {
                continue;
            }
            let Concept::And(parts) = &concepts[and] else {
                unreachable!()
            };
            let count = self.conjunctions.entry((x, and)).or_default();
            *count += 1;
            if *count == parts.len() {
                self.mark(x, and);
            }
        }
        for &(r, exists) in &rules.existentials[c] {
            if r == UNIVERSAL {
                if self.universal.insert(exists) {
                    for y in self.labels.keys().copied().collect::<Vec<_>>() {
                        self.enqueue(y, exists, true);
                    }
                }
            } else if let Some(sources) = self.incoming.get(&(x, r)) {
                for y in sources.iter().copied().collect::<Vec<_>>() {
                    self.enqueue(y, exists, true);
                }
            }
        }
        match concepts[c] {
            Concept::Top => self.add_node(rules, x),
            Concept::Nominal if self.representative(c + 1) != x => self.merges.push((c + 1, x)),
            Concept::Data(..) => {
                self.dirty_data.insert(x);
            }
            Concept::HasSelf(r) => self.real_loop(rules, x, r),
            Concept::Some(r, d) if !fact.witnessed => {
                let witnessed = if r == UNIVERSAL {
                    self.universal.contains(&c)
                        || self.labels.values().any(|labels| labels.contains(&d))
                } else {
                    self.outgoing
                        .get(&(x, r))
                        .is_some_and(|ys| ys.iter().any(|y| self.labels[y].contains(&d)))
                };
                if !witnessed {
                    let y = self.representative(c + 1);
                    self.mark(y, TOP);
                    self.mark(y, d);
                    if r != UNIVERSAL {
                        self.edge(x, r, y);
                    }
                }
            }
            _ => {}
        }
    }

    fn connect(&mut self, rules: &Rules, x: Id, r: Id, y: Id, direct: bool) {
        let Some(role) = rules.roles.get(&r) else {
            return;
        };
        for &range in &role.ranges {
            self.mark(y, range);
        }
        for &sup in &role.supers {
            self.edge(x, sup, y);
        }
        if x == y
            && !role.self_concepts.is_empty()
            && self.labels[&x]
                .iter()
                .any(|&c| rules.source.concepts[c] == Concept::Nominal)
        {
            self.real_loop(rules, x, r);
        }
        if !role.fillers.is_empty() {
            let mut entailed: Vec<Id> = Vec::new();
            let labels = &self.labels[&y];
            if labels.len() < role.fillers.len() {
                for c in labels {
                    if let Some(ids) = role.fillers.get(c) {
                        entailed.extend(ids);
                    }
                }
            } else {
                for (c, ids) in &role.fillers {
                    if labels.contains(c) {
                        entailed.extend(ids);
                    }
                }
            }
            for c in entailed {
                self.enqueue(x, c, true);
            }
        }
        // For transitivity, extend each known path by a single generating
        // edge. Joining two arbitrary derived paths repeats every split.
        if role.transitive && r != UNIVERSAL {
            if direct {
                self.direct.entry((x, r)).or_default().push(y);
                if let Some(starts) = self.incoming.get(&(x, r)) {
                    for start in starts.iter().copied().collect::<Vec<_>>() {
                        self.insert_edge(start, r, y, false);
                    }
                }
            }
            if let Some(ends) = self.direct.get(&(y, r)) {
                for end in ends.clone() {
                    self.insert_edge(x, r, end, false);
                }
            }
        }
        for &(chain, position) in &role.paths {
            let (path, sup) = &rules.source.chains[chain];
            let starts = endpoints(&self.incoming, x, path[..position].iter().rev());
            if starts.is_empty() {
                continue;
            }
            let ends = endpoints(&self.outgoing, y, path[position + 1..].iter());
            for from in starts {
                for &to in &ends {
                    self.edge(from, *sup, to);
                }
            }
        }
    }

    fn data_rules(&mut self, rules: &Rules, x: Id) -> Option<()> {
        let o = rules.source;
        let mut witnesses = Vec::new();
        for &c in &self.labels[&x] {
            if let Concept::Data(r, mut range) = o.concepts[c] {
                let roles = &rules.data_supers[&r];
                if roles.contains(&EMPTY) {
                    return None;
                }
                for role in roles {
                    if let Some(allowed) = rules.data_ranges.get(role) {
                        range = range.meet(*allowed);
                    }
                }
                witnesses.push((roles.clone(), range));
            }
        }
        // Each shared functional property or concrete value connects two
        // witnesses. Union their components before testing the combined ranges.
        let mut components: Vec<usize> = (0..witnesses.len()).collect();
        let mut owner = BTreeMap::new();
        for (i, (roles, range)) in witnesses.iter().enumerate() {
            for token in roles
                .intersection(&o.functional)
                .map(|&r| (false, r))
                .chain(range.literal.map(|v| (true, v)))
            {
                if let Some(other) = owner.insert(token, i) {
                    let mut root = other;
                    while components[root] != root {
                        root = components[root];
                    }
                    components[root] = i;
                }
            }
        }
        let mut concrete = BTreeSet::new();
        for i in 0..witnesses.len() {
            let roles = std::mem::take(&mut witnesses[i].0);
            let range = witnesses[i].1;
            let root = components[i];
            if root != i {
                witnesses[root].0.extend(roles);
                witnesses[root].1 = witnesses[root].1.meet(range);
                continue;
            }
            if range.types == 0 {
                return None;
            }
            for role in roles {
                // A literal can match the general range tests and its own
                // singleton, never all the other values of this property.
                let values = std::iter::once(None).chain(range.literal.map(Some));
                for tests in values.filter_map(|v| rules.data_tests.get(&(role, v))) {
                    for &(c, t) in tests {
                        if range.within(t) {
                            self.mark(x, c);
                        }
                    }
                }
                if let Some(value) = range.literal {
                    concrete.insert((role, value));
                }
            }
        }
        self.concrete.insert(x, concrete);
        Some(())
    }

    fn key_merges(&mut self, rules: &Rules, names: &[Id]) {
        if rules.source.keys.is_empty() || names.len() < 2 {
            return;
        }
        let named: BTreeSet<_> = names.iter().map(|&a| self.representative(a + 1)).collect();
        for key in &rules.source.keys {
            // Group on one key property, then verify the remaining properties
            // pairwise. Never enumerate a product of multi-valued columns.
            let mut groups: BTreeMap<Id, Vec<Id>> = BTreeMap::new();
            let mut data = key.data.as_slice();
            let mut objects = key.objects.as_slice();
            let candidates = named
                .iter()
                .copied()
                .filter(|x| self.labels[x].contains(&key.class));
            if let Some((&r, rest)) = data.split_first() {
                data = rest;
                for x in candidates {
                    if let Some(values) = self.concrete.get(&x) {
                        for &(_, v) in values.range((r, 0)..=(r, Id::MAX)) {
                            groups.entry(v).or_default().push(x);
                        }
                    }
                }
            } else if let Some((&r, rest)) = objects.split_first().filter(|&(&r, _)| r != UNIVERSAL)
            {
                objects = rest;
                for x in candidates {
                    if let Some(targets) = self.outgoing.get(&(x, r)) {
                        for &v in targets.intersection(&named) {
                            groups.entry(v).or_default().push(x);
                        }
                    }
                }
            } else {
                groups.insert(0, candidates.collect());
            }
            for group in groups.values() {
                for (i, &x) in group.iter().enumerate() {
                    for &y in &group[..i] {
                        if self.shares_values(&named, x, y, objects, data) {
                            self.merges.push((x, y));
                            // With no more columns the whole group is equal.
                            if data.is_empty() && objects.is_empty() {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    fn shares_values(
        &self,
        named: &BTreeSet<Id>,
        x: Id,
        y: Id,
        objects: &[Id],
        data: &[Id],
    ) -> bool {
        objects.iter().all(|&r| {
            r == UNIVERSAL
                || match (self.outgoing.get(&(x, r)), self.outgoing.get(&(y, r))) {
                    (Some(a), Some(b)) => a.intersection(b).any(|z| named.contains(z)),
                    _ => false,
                }
        }) && data
            .iter()
            .all(|&r| match (self.concrete.get(&x), self.concrete.get(&y)) {
                (Some(a), Some(b)) => a.intersection(b).any(|&(p, _)| p == r),
                _ => false,
            })
    }

    // Coalesce an entire batch of equalities before replaying the surviving
    // facts. This also exposes any new joins across previously distinct nodes.
    fn merge(&mut self, rules: &Rules) {
        for (x, y) in std::mem::take(&mut self.merges) {
            let (x, y) = (self.representative(x), self.representative(y));
            if x != y {
                self.parent.insert(x.max(y), x.min(y));
            }
        }
        for node in self.parent.keys().copied().collect::<Vec<_>>() {
            self.parent.insert(node, self.representative(node));
        }
        let mut next = Self {
            parent: std::mem::take(&mut self.parent),
            ..Self::default()
        };
        for (x, cs) in std::mem::take(&mut self.labels) {
            for c in cs {
                next.mark(x, c);
            }
        }
        for ((x, r), ys) in &self.outgoing {
            for &y in ys {
                next.edge(next.representative(*x), *r, next.representative(y));
            }
        }
        for &(x, r) in &self.loops {
            next.real_loop(rules, next.representative(x), r);
        }
        *self = next;
    }

    pub fn complete(&mut self, rules: &Rules, names: &[Id]) -> Option<()> {
        loop {
            while !self.clash {
                if let Some(fact) = self.facts.pop_front() {
                    if names.is_empty()
                        && matches!(rules.source.concepts[fact.concept], Concept::Possible(_))
                    {
                        self.proxies.push(fact);
                    }
                    self.fact(rules, fact);
                } else if let Some((x, r, y, direct)) = self.edges.pop_front() {
                    self.connect(rules, x, r, y, direct);
                } else if let Some(x) = self.dirty_data.pop_first() {
                    self.data_rules(rules, x)?;
                } else {
                    break;
                }
            }
            if self.clash {
                return None;
            }
            self.key_merges(rules, names);
            if self.merges.is_empty() {
                // Completed trials stay alive for later transfers. Release
                // temporary queue storage while retaining their indexed facts.
                self.facts = VecDeque::new();
                self.edges = VecDeque::new();
                return Some(());
            }
            self.merge(rules);
        }
    }
}

// Propagate a delta edge in either direction, deduplicating each layer so that
// long chains with cyclic or branching roles do not enumerate individual paths.
fn endpoints<'a>(
    edges: &Neighbors,
    start: Id,
    steps: impl Iterator<Item = &'a Id>,
) -> BTreeSet<Id> {
    let mut ends = BTreeSet::from([start]);
    for &step in steps {
        ends = ends
            .into_iter()
            .filter_map(|s| edges.get(&(s, step)))
            .flatten()
            .copied()
            .collect();
        if ends.is_empty() {
            break;
        }
    }
    ends
}
