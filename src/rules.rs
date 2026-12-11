//! Index the immutable part of a batch once. Role identifiers can be sparse.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

type DataTests = BTreeMap<(Id, Option<Id>), Vec<(Id, Range)>>;

#[derive(Default)]
pub(crate) struct Role {
    pub ranges: Vec<Id>,
    pub self_concepts: Vec<Id>,
    pub supers: Vec<Id>,
    pub transitive: bool,
    // A new edge can occupy any matching position in a property chain.
    pub paths: Vec<(usize, usize)>,
    pub fillers: BTreeMap<Id, Vec<Id>>,
}

pub(crate) struct Rules<'a> {
    pub source: &'a Ontology,
    pub implies: Vec<Vec<Id>>,
    pub conjunctions: Vec<Vec<Id>>,
    pub names: Vec<Id>,
    pub reflexive: Vec<Id>,
    pub roles: BTreeMap<Id, Role>,
    pub existentials: Vec<Vec<(Id, Id)>>,
    pub data_supers: BTreeMap<Id, BTreeSet<Id>>,
    pub data_ranges: BTreeMap<Id, Range>,
    pub data_tests: DataTests,
    pub modal: bool,
}

impl<'a> Rules<'a> {
    /// When only named subjects can require a nominal, anonymous points may
    /// form a disjoint component. The universal role would connect components.
    /// Unknown/forward references conservatively keep the full named test.
    pub fn independent_roots(&self) -> Vec<bool> {
        if self.names.is_empty() || self.roles.contains_key(&UNIVERSAL) {
            return Vec::new();
        }
        let mut free = Vec::with_capacity(self.source.concepts.len());
        for concept in &self.source.concepts {
            let independent = |c: &Id| free.get(*c).copied().unwrap_or(false);
            free.push(match concept {
                Concept::Nominal => false,
                Concept::And(parts) => parts.iter().all(independent),
                Concept::Some(_, body) | Concept::Possible(body) => independent(body),
                _ => true,
            });
        }
        for &(a, b) in &self.source.inclusions {
            if !free[b] && self.source.concepts[a] != Concept::Nominal {
                return Vec::new();
            }
        }
        if self.source.ranges.iter().any(|&(_, c)| !free[c]) {
            return Vec::new();
        }
        free
    }

    pub fn new(o: &'a Ontology) -> Self {
        let n = o.concepts.len();
        let mut rules = Self {
            source: o,
            implies: vec![vec![]; n],
            conjunctions: vec![vec![]; n],
            names: vec![],
            reflexive: vec![],
            roles: BTreeMap::new(),
            existentials: vec![vec![]; n],
            data_supers: BTreeMap::new(),
            data_ranges: BTreeMap::new(),
            data_tests: BTreeMap::new(),
            modal: false,
        };
        for &(a, b) in &o.inclusions {
            rules.implies[a].push(b);
        }
        for (id, concept) in o.concepts.iter().enumerate() {
            match concept {
                Concept::Possible(body) => {
                    rules.implies[*body].push(id);
                    rules.modal = true;
                }
                Concept::And(parts) => {
                    if parts.is_empty() {
                        rules.implies[TOP].push(id);
                    }
                    for &part in parts {
                        rules.implies[id].push(part);
                        rules.conjunctions[part].push(id);
                    }
                }
                Concept::Some(r, body) => {
                    rules.existentials[*body].push((*r, id));
                    rules
                        .roles
                        .entry(*r)
                        .or_default()
                        .fillers
                        .entry(*body)
                        .or_default()
                        .push(id);
                }
                Concept::HasSelf(r) => rules.roles.entry(*r).or_default().self_concepts.push(id),
                Concept::Nominal => rules.names.push(id),
                Concept::Data(r, range) => {
                    rules
                        .data_tests
                        .entry((*r, range.literal))
                        .or_default()
                        .push((id, *range));
                }
                _ => {}
            }
        }
        for (index, (path, sup)) in o.chains.iter().enumerate() {
            match path.as_slice() {
                [] => rules.reflexive.push(*sup),
                [r] => rules.roles.entry(*r).or_default().supers.push(*sup),
                [r, s] if r == sup && s == sup => {
                    rules.roles.entry(*r).or_default().transitive = true;
                }
                _ => {
                    for (position, &r) in path.iter().enumerate() {
                        rules
                            .roles
                            .entry(r)
                            .or_default()
                            .paths
                            .push((index, position));
                    }
                }
            }
        }
        for &(r, c) in &o.ranges {
            rules.roles.entry(r).or_default().ranges.push(c);
        }
        let mut direct: BTreeMap<Id, Vec<Id>> = BTreeMap::new();
        for &(a, b) in &o.data_inclusions {
            direct.entry(a).or_default().push(b);
        }
        for &(r, range) in &o.data_ranges {
            rules
                .data_ranges
                .entry(r)
                .and_modify(|v| *v = v.meet(range))
                .or_insert(range);
        }
        for &(r, _) in rules.data_tests.keys() {
            if rules.data_supers.contains_key(&r) {
                continue;
            }
            let mut supers = BTreeSet::new();
            let mut todo = vec![r];
            while let Some(p) = todo.pop() {
                if supers.insert(p) {
                    if let Some(parents) = direct.get(&p) {
                        todo.extend(parents);
                    }
                }
            }
            rules.data_supers.insert(r, supers);
        }
        rules
    }
}
