//! A pointed S4 ontology. Class and property assertions hold at the evaluation world.
//! Inclusions and the remaining laws hold throughout its accessible worlds.
//! Concept numbers 0 and 1 denote top and bottom, respectively.
mod local;
mod modal;
pub mod protocol;
mod rules;

pub use modal::Classifier;

use std::collections::BTreeSet;

pub type Id = usize;
pub const TOP: Id = 0;
pub const BOTTOM: Id = 1;
// Object and data properties use separate number spaces with the same built-ins.
pub const UNIVERSAL: Id = 0;
pub const EMPTY: Id = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// Bit i represents exact datatype i in the finite partition of the EL data domain.
    pub types: u32,
    /// Distinct IDs must denote distinct *values*, after lexical decoding.
    pub literal: Option<Id>,
}

impl Range {
    fn meet(self, other: Self) -> Self {
        let incompatible = matches!((self.literal, other.literal), (Some(a), Some(b)) if a != b);
        Self {
            types: if incompatible {
                0
            } else {
                self.types & other.types
            },
            literal: self.literal.or(other.literal),
        }
    }

    fn within(self, other: Self) -> bool {
        self.types & !other.types == 0 && (other.literal.is_none() || self.literal == other.literal)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Concept {
    Top,
    Bottom,
    Atom,
    Nominal,
    And(Vec<Id>),
    Some(Id, Id),
    HasSelf(Id),
    Data(Id, Range),
    Possible(Id),
}

#[derive(Default, Clone)]
pub struct Key {
    pub class: Id,
    pub objects: Vec<Id>,
    pub data: Vec<Id>,
}

#[derive(Clone)]
pub struct Ontology {
    pub concepts: Vec<Concept>,
    /// (nominal, class expression) pairs required together at the evaluation world.
    pub actual: BTreeSet<(Id, Id)>,
    /// Necessary inclusions. A nominal on the left asserts necessary membership.
    pub inclusions: BTreeSet<(Id, Id)>,
    pub chains: Vec<(Vec<Id>, Id)>,
    pub ranges: Vec<(Id, Id)>,
    pub data_inclusions: Vec<(Id, Id)>,
    pub data_ranges: Vec<(Id, Range)>,
    pub functional: BTreeSet<Id>,
    /// Necessary keys compare values within each accessible world.
    pub keys: Vec<Key>,
}

impl Default for Ontology {
    fn default() -> Self {
        Self {
            concepts: vec![Concept::Top, Concept::Bottom],
            actual: Default::default(),
            inclusions: Default::default(),
            chains: vec![],
            ranges: vec![],
            data_inclusions: vec![],
            data_ranges: vec![],
            functional: Default::default(),
            keys: vec![],
        }
    }
}

impl Ontology {
    pub fn add(&mut self, concept: Concept) -> Id {
        let id = self.concepts.len();
        self.concepts.push(concept);
        id
    }

    /// All necessary superclasses of lhs, including all expressions in case of a clash.
    pub fn superclasses(&self, lhs: Id) -> BTreeSet<Id> {
        Classifier::new(self).superclasses(lhs)
    }
}
