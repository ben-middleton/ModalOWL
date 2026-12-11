//! Demand-driven saturation. A guard is a proxy, optionally restricted to a
//! rigid name. A child sends its point and named observations to exactly the
//! parent nodes that witnessed its guard. Only name equality is unconditional.
use super::*;
use crate::local::World;
use crate::rules::Rules;
use std::collections::{BTreeMap, BTreeSet};

type Guard = (Id, Option<Id>);
type Observation = (Option<Id>, Id);

struct Trial {
    world: World,
    parents: BTreeSet<(usize, Id)>,
    rows: BTreeSet<Observation>,
}

impl Trial {
    fn new(world: World) -> Self {
        Self {
            world,
            parents: BTreeSet::new(),
            rows: BTreeSet::new(),
        }
    }

    fn point_proxies<'a>(&'a self, rules: &'a Rules) -> impl Iterator<Item = Id> + 'a {
        self.world.labels[&0]
            .iter()
            .copied()
            .filter(|&c| matches!(rules.source.concepts[c], Concept::Possible(_)))
    }
}

struct Table<'a> {
    rules: &'a Rules<'a>,
    names: &'a [Id],
    trials: Vec<Trial>,
    children: BTreeMap<Guard, usize>,
    equalities: BTreeSet<(Id, Id)>,
    pending: BTreeSet<usize>,
}

impl<'a> Table<'a> {
    fn send(&mut self, parent: usize, point: Id, (name, c): Observation) {
        let x = name.map_or(point, |a| a + 1);
        if self.trials[parent].world.enqueue(x, c, true) {
            self.pending.insert(parent);
        }
    }

    fn subscribe(&mut self, parent: usize, x: Id, guard: Guard, body: Id) {
        let child = *self.children.entry(guard).or_insert_with(|| {
            let mut w = World::new(self.names, body, guard.1);
            for &(a, b) in &self.equalities {
                w.enqueue(a + 1, b, true);
            }
            let index = self.trials.len();
            self.trials.push(Trial::new(w));
            self.pending.insert(index);
            index
        });
        if self.trials[child].parents.insert((parent, x)) {
            let trial = &self.trials[child];
            let existing: Vec<_> = if self.names.is_empty() {
                trial.point_proxies(self.rules).map(|c| (None, c)).collect()
            } else {
                trial.rows.iter().copied().collect()
            };
            for row in existing {
                self.send(parent, x, row);
            }
        }
    }

    fn saturate(&mut self, cache: &BTreeMap<Id, Vec<Id>>) -> Option<()> {
        while let Some(index) = self.pending.pop_last() {
            let trial = &mut self.trials[index];
            trial.world.complete(self.rules, self.names)?;
            let mut guards = vec![];
            let mut rows = vec![];
            let mut equalities = vec![];
            let concepts = &self.rules.source.concepts;
            if self.names.is_empty() {
                for fact in std::mem::take(&mut trial.world.proxies) {
                    let c = fact.concept;
                    if index != 0 && fact.node == 0 {
                        rows.push((None, c));
                    }
                    // The child that transferred this proxy will forward its
                    // consequences too. No second subscription is necessary
                    // unless rigid names could impose a new tag on the point.
                    let Concept::Possible(body) = concepts[c] else {
                        unreachable!()
                    };
                    if !fact.witnessed && !trial.world.labels[&fact.node].contains(&body) {
                        guards.push((fact.node, (c, None), body));
                    }
                }
            } else {
                for (&x, labels) in &trial.world.labels {
                    let names: Vec<_> = labels
                        .iter()
                        .copied()
                        .filter(|&c| concepts[c] == Concept::Nominal)
                        .collect();
                    // A spanning tree of equalities suffices for the whole class.
                    for &b in names.iter().skip(1) {
                        if self.equalities.insert((names[0], b)) {
                            equalities.push((names[0], b));
                        }
                    }
                    for &c in labels {
                        if index != 0
                            && x == 0
                            && matches!(concepts[c], Concept::Nominal | Concept::Possible(_))
                            && trial.rows.insert((None, c))
                        {
                            rows.push((None, c));
                        }
                        let Concept::Possible(body) = concepts[c] else {
                            continue;
                        };
                        // This world already witnesses the possibility by reflexivity.
                        // Its labels satisfy every transfer from that seed.
                        if !labels.contains(&body) {
                            guards.push((x, (c, None), body));
                            for &a in &names {
                                guards.push((x, (c, Some(a)), body));
                            }
                        }
                        if index != 0 {
                            for &a in &names {
                                if trial.rows.insert((Some(a), c)) {
                                    rows.push((Some(a), c));
                                }
                            }
                        }
                    }
                }
            }
            if !rows.is_empty() {
                for (parent, x) in trial.parents.iter().copied().collect::<Vec<_>>() {
                    for &row in &rows {
                        self.send(parent, x, row);
                    }
                }
            }
            for (a, b) in equalities {
                for i in 0..self.trials.len() {
                    self.send(i, 0, (Some(a), b));
                }
            }
            for (x, guard, body) in guards {
                if let Some(cached) = cache.get(&guard.0).filter(|_| self.names.is_empty()) {
                    for &p in cached {
                        self.send(index, x, (None, p));
                    }
                } else {
                    self.subscribe(index, x, guard, body);
                }
            }
        }
        Some(())
    }
}

/// Compile an ontology once and reuse its indices for multiple subclass queries.
pub struct Classifier<'a> {
    rules: Rules<'a>,
    independent: Vec<bool>,
    consistent: Option<bool>,
    // Without rigid names, trials exchange only conditional proxy implications.
    // A completed child's consequences then hold independently of the root.
    cache: BTreeMap<Id, Vec<Id>>,
}

impl<'a> Classifier<'a> {
    pub fn new(source: &'a Ontology) -> Self {
        let rules = Rules::new(source);
        Self {
            independent: rules.independent_roots(),
            rules,
            consistent: None,
            cache: BTreeMap::new(),
        }
    }

    pub fn superclasses(&mut self, lhs: Id) -> BTreeSet<Id> {
        self.try_superclasses(lhs)
            .unwrap_or_else(|| (0..self.rules.source.concepts.len()).collect())
    }

    pub(crate) fn try_superclasses(&mut self, lhs: Id) -> Option<BTreeSet<Id>> {
        if lhs == BOTTOM || self.consistent == Some(false) {
            return None;
        }
        // A named component must still be consistent, even if it cannot
        // influence this root. Check it once for the whole classification.
        let independent = lhs != TOP && self.independent.get(lhs) == Some(&true);
        if independent && self.consistent.is_none() {
            self.try_superclasses(TOP)?;
        }
        let result = self.evaluate(lhs, independent);
        if lhs == TOP {
            self.consistent = Some(result.is_some());
        }
        result
    }

    fn evaluate(&mut self, lhs: Id, independent: bool) -> Option<BTreeSet<Id>> {
        let names = if independent {
            &[][..]
        } else {
            self.rules.names.as_slice()
        };
        let mut root = World::new(names, lhs, None);
        if !self.rules.modal {
            root.complete(&self.rules, names)?;
            return root.labels.remove(&0);
        }
        let mut table = Table {
            rules: &self.rules,
            names,
            trials: vec![Trial::new(root)],
            children: BTreeMap::new(),
            equalities: BTreeSet::new(),
            pending: BTreeSet::from([0]),
        };
        table.saturate(&self.cache)?;
        if names.is_empty() {
            for ((proxy, _), index) in table.children {
                self.cache.insert(
                    proxy,
                    table.trials[index].point_proxies(&self.rules).collect(),
                );
            }
        }
        table.trials[0].world.labels.remove(&0)
    }
}
