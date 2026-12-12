//! Demand-driven saturation. Actual assertions seed the evaluation world.
//! A modal successor shares its point and the rigid names with its parent.
//! A subclass counterexample can be a new object at an accessible world,
//! so that test shares only the names. Name equality is unconditional.
use super::*;
use crate::local::World;
use crate::rules::Rules;
use std::collections::{BTreeMap, BTreeSet};

type Guard = (Id, Option<Id>);
type Observation = (Option<Id>, Id);

struct Trial {
    world: World,
    parents: BTreeSet<(usize, Option<Id>)>,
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
    fn send(&mut self, parent: usize, point: Option<Id>, (name, c): Observation) {
        let Some(x) = name.map(|a| a + 1).or(point) else {
            return;
        };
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
        if self.trials[child].parents.insert((parent, Some(x))) {
            let trial = &self.trials[child];
            let existing: Vec<_> = if self.names.is_empty() {
                trial.point_proxies(self.rules).map(|c| (None, c)).collect()
            } else {
                trial.rows.iter().copied().collect()
            };
            for row in existing {
                self.send(parent, Some(x), row);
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
                    self.send(i, None, (Some(a), b));
                }
            }
            for (x, guard, body) in guards {
                if let Some(cached) = cache.get(&guard.0).filter(|_| self.names.is_empty()) {
                    for &p in cached {
                        self.send(index, Some(x), (None, p));
                    }
                } else {
                    self.subscribe(index, x, guard, body);
                }
            }
        }
        Some(())
    }
}

#[derive(PartialEq)]
enum Scope {
    Actual,
    Necessary,
}

/// Compile an ontology once and reuse its indices for a batch of questions.
pub struct Classifier<'a> {
    rules: Rules<'a>,
    independent: Vec<bool>,
    actual: Option<World>,
    inconsistent: bool,
    // Without rigid names, trials exchange only conditional proxy implications.
    // A completed child's consequences then hold independently of the root.
    cache: BTreeMap<Id, Vec<Id>>,
}

impl<'a> Classifier<'a> {
    pub fn new(source: &'a Ontology) -> Self {
        let rules = Rules::new(source);
        for &(a, _) in &source.actual {
            assert_eq!(source.concepts[a], Concept::Nominal, "expected a nominal");
        }
        Self {
            // The evaluation world must retain the entire assertion signature.
            independent: if source.actual.is_empty() {
                rules.independent_roots()
            } else {
                Vec::new()
            },
            rules,
            actual: None,
            inconsistent: false,
            cache: BTreeMap::new(),
        }
    }

    // One saturation with no extra assumptions supplies every entailed
    // actual type for every name, including names identified by a key.
    fn evaluation_world(&mut self) -> Option<&World> {
        if self.actual.is_none() && !self.inconsistent {
            self.actual = self.evaluate(TOP, Scope::Actual, false);
            self.inconsistent = self.actual.is_none();
        }
        self.actual.as_ref()
    }

    pub fn is_consistent(&mut self) -> bool {
        self.evaluation_world().is_some()
    }

    /// Entailed actual types of a nominal, or None for an inconsistent ontology.
    /// The returned set includes singleton classes for all equal names.
    pub fn types(&mut self, subject: Id) -> Option<&BTreeSet<Id>> {
        assert_eq!(self.rules.source.concepts[subject], Concept::Nominal);
        self.evaluation_world()
            .map(|w| &w.labels[&w.representative(subject + 1)])
    }

    /// Actual class assertion entailment. As for subsumption, inconsistency
    /// entails every assertion. The subject must be a nominal.
    pub fn is_instance(&mut self, subject: Id, class: Id) -> bool {
        self.types(subject)
            .is_none_or(|types| types.contains(&class))
    }

    /// Can the class have an instance at a point satisfying the ontology?
    pub fn is_satisfiable(&mut self, class: Id) -> bool {
        if class == BOTTOM || self.inconsistent {
            return false;
        }
        if class == TOP {
            return self.is_consistent();
        }
        if self.rules.source.actual.is_empty() {
            return self.try_superclasses(class).is_some();
        }
        self.evaluate(class, Scope::Actual, false).is_some()
    }

    /// Necessary superclass entailment, also when lhs is a nominal.
    pub fn superclasses(&mut self, lhs: Id) -> BTreeSet<Id> {
        self.try_superclasses(lhs)
            .unwrap_or_else(|| (0..self.rules.source.concepts.len()).collect())
    }

    pub(crate) fn try_superclasses(&mut self, lhs: Id) -> Option<BTreeSet<Id>> {
        if lhs == BOTTOM || self.inconsistent {
            return None;
        }
        if lhs == TOP && self.rules.source.actual.is_empty() {
            return self.evaluation_world().map(|w| w.labels[&0].clone());
        }
        // A named component must still be consistent, even if it cannot
        // influence this root. Check it once for the whole classification.
        let independent = lhs != TOP && self.independent.get(lhs) == Some(&true);
        if independent {
            self.evaluation_world()?;
        }
        let result = self.evaluate(lhs, Scope::Necessary, independent);
        if lhs == TOP && result.is_none() {
            self.inconsistent = true;
        }
        result.map(|mut w| w.labels.remove(&0).unwrap())
    }

    fn evaluate(&mut self, lhs: Id, scope: Scope, independent: bool) -> Option<World> {
        let names = if independent {
            &[][..]
        } else {
            self.rules.names.as_slice()
        };
        let assertions = &self.rules.source.actual;
        let separate = scope == Scope::Necessary && !assertions.is_empty();
        let mut root = World::new(names, if separate { TOP } else { lhs }, None);
        for &(subject, class) in assertions {
            root.enqueue(subject + 1, class, false);
        }
        if !self.rules.modal && !separate {
            root.complete(&self.rules, names)?;
            return Some(root);
        }
        let mut table = Table {
            rules: &self.rules,
            names,
            trials: vec![Trial::new(root)],
            children: BTreeMap::new(),
            equalities: BTreeSet::new(),
            pending: BTreeSet::from([0]),
        };
        // For X ⊑ Y, look for an X outside Y at some accessible world.
        // It may have a larger domain than the root. Do not identify the
        // two points or copy the root's actual assertions to the witness.
        // Even with no diamonds, the two tests can force rigid equalities.
        if separate {
            let mut witness = Trial::new(World::new(names, lhs, None));
            witness.parents.insert((0, None));
            table.trials.push(witness);
            table.pending.insert(1);
        }
        table.saturate(&self.cache)?;
        if names.is_empty() {
            for ((proxy, _), index) in table.children {
                self.cache.insert(
                    proxy,
                    table.trials[index].point_proxies(&self.rules).collect(),
                );
            }
        }
        Some(table.trials.swap_remove(usize::from(separate)).world)
    }
}
