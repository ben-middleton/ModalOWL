# Lean verification of modal OWL 2 EL

This project verifies the reduction in section 4 of [*Subsumption for OWL 2 EL with S4 Possibility and the Role of Property Ranges*](paper/adding-a-possibility-operator-to-el.pdf#page=9). The starting point is a single OWL axiom list. Class assertions and positive and negative object and data property assertions hold at the evaluation world. Subclass axioms and keys hold throughout its accessible worlds. Given a correct ordinary consistency procedure, [`ModalEL.pointed_profile_ordinary`](ModalEL.lean) proves that the answer has the specified meaning at every point satisfying the ontology. It bounds the number and size of the ordinary queries by polynomials. The semantics allows nested possibility, singleton nominals, varying nonempty object domains and different names for the same object.

**Where polynomial time applies.** The paper proves P-completeness when the chain-range check accounts for equivalent object properties. First treat each equivalence as mutual subproperty inclusions. Then check that every range inherited by the head of a property chain is also inherited by its last role. Section 4.7 proves the cost of the ordinary consistency step on these inputs. The modal reduction and its query bounds hold independently of that condition.

**Why the distinction matters.** The literal test in [OWL 2 EL §2.2.6](https://www.w3.org/TR/owl2-profiles/#Global_Restrictions) follows explicit subproperty axioms. A range on an equivalent property can escape that test. Proposition 1 shows how this admits an EXPTIME-hard fragment even without possibility. [`RangeExample.lean`](ModalEL/RangeExample.lean) verifies the local encoding of a universal restriction and its different outcomes under the two checks. The hardness argument uses the [Horn-ALC reduction in §6.2](https://iccl.inf.tu-dresden.de/w/images/c/cb/TOCL-2011-0035.pdf#page=32).

**Actual and necessary instances.** The [query translation and examples](pointed-membership.md) cover consistency, satisfiability at the point, checking both kinds of membership and computing the necessary class hierarchy. A necessary assertion uses the singleton inclusion `{a} SubClassOf C`. Use a has-value restriction for `C` to require an edge throughout the accessible worlds.

## Reproduce the verification

Run these commands in this directory with Lean 4.19.0 and Lake installed. All imports come from the project or the Lean distribution.

```sh
lake build
lake env lean --trust=0 Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) checks the selected results' transitive axiom dependencies against an allowlist. The main theorem uses `propext`, `Classical.choice`, and `Quot.sound`. [Replay.lean](Replay.lean) separately submits the safe, total declarations of each project module to Lean's kernel against that module's imports. The S4 laws `C ⊑ ◇C`, `◇◇C = ◇C` and the rigid-nominal identity `◇{a} = {a}` are [proved without axioms](ModalEL/Logic.lean).

## What the theorem assumes

- The input is the finite axiom closure in OWL abstract syntax. Supply a canonical ordering for unordered OWL operands, resolved identifiers, and decoded literals with one index per distinct value. The [split into actual assertions and necessary laws](ModalEL/PointedOWL.lean) precedes normalization. The logical normalization of property assertions, equivalences, disjointness, domains, and has-value restrictions is checked. The separate datatype compiler takes definitions in dependency order and limits each range to at most 19 primitive leaves plus one per distinct decoded literal value. The main theorem takes the resulting ranges as input. Document parsing, import resolution, lexical decoding, and validation of the input's OWL global restrictions are external. [Surface syntax and normalization](ModalEL/Normalization.lean) · [Datatype definitions](ModalEL/Datatypes.lean) · [OWL 2 EL profile](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL)
- Worlds share a data domain. `DataMap` records the exact type of each value and supplies fresh values of every exact type outside the finite literal vocabulary. The formalization proves the common-type law, constructs an explicit symbolic map, and proves ordinary consistency is invariant across admissible maps that agree on the decoded literals. Identifying these types with the W3C numeric, string, time, binary, IRI, and XML value spaces uses the standard datatype interpretations. [Datatype model](ModalEL/Logic.lean) · [Invariance proof](ModalEL/DataTransport.lean) · [OWL 2 datatype maps](https://www.w3.org/TR/owl2-syntax/#Datatype_Maps)
- `CorrectOnQueries` requires agreement with ordinary satisfiability for every fact list within the length bound, including lists the algorithm may never visit. The auxiliary all-worlds algorithm [`full_profile`](ModalEL.lean) uses separate class and proxy indices. [`full_profile_ordinary`](ModalEL.lean) exports the proxies to fresh class names while preserving consistency and query size. The paper supplies the ordinary decision procedure, the reduction from monotone circuit value, and the separate nominal-free argument in Section 3. Lean checks the modal algorithm, the one-world embedding and the reduction to atomic queries. A concrete reasoner's correctness and machine running time are outside this proof. [Ordinary query export](ModalEL/Ordinary.lean) · [Oracle interface](ModalEL/Verification.lean) · [Atomic queries](ModalEL/LowerBound.lean)

## Following the proof

| Statement | Lean declaration |
| --- | --- |
| Consistency, actual satisfiability, membership and subclass entailment use the intended test at each point | [`consistency_test`, `satisfiability_test`, `instance_test`, `subclass_test`](ModalEL/PointedOWL.lean) |
| The split preserves entailment, using a fresh class to guard negative assertions | [`split_correct`, `owl_entails_iff`](ModalEL/PointedOWL.lean) |
| Property queries test actual membership or the impossibility of an edge at the point | [`object_test`, `data_test`, `negative_object_test`, `negative_data_test`](ModalEL/PointedOWL.lean) |
| A point test or necessary inclusion reduces to one all-worlds inclusion | [`reduction`](ModalEL/Pointed.lean) and [`translation_correct`](ModalEL/PointedOWL.lean) |
| Necessary surface laws and their normal forms agree at every world | [`normalize_correct`](ModalEL/Normalization.lean) |
| Replacing nested diamonds by proxies preserves countermodels in both directions | [`Source.counter_equiv`](ModalEL/Source.lean) |
| Ordinary consistency implements the pointed tests | [`ordinary_spec`](ModalEL/Queries.lean) |
| Saturation rules preserve every modal countermodel | [`invariant_add`](ModalEL/Tests.lean) |
| One local model realizes precisely the entailed observations in a finite list | [`simultaneous`](ModalEL/Materialization.lean) |
| A consistent closed table unfolds into a varying-domain S4 countermodel | [`counter_of_closed`](ModalEL/Completeness.lean) and [`Diagram.proxy_exact`](ModalEL/Tree.lean) |
| Generated inclusions preserve the permitted self roles | [`profile_preservation`](ModalEL/Profile.lean) |
| Both forms of the range check survive query construction and export | [`range_condition_preserved`, `expanded_range_preserved`, `export_literal_range`, `export_expanded_range`](ModalEL/RangeCondition.lean) |
| The classifier enumerates exactly the necessary atomic inclusions over a finite signature | [`Pointed.hierarchy_correct`](ModalEL/PointedBounds.lean) |

The local-model proof selects finitely many data witnesses per subject. All named subjects in one factor share a witness pool, so a common encoded key value decodes consistently at both subjects. This proves the simultaneous-observation lemma even for object and data keys and functional data properties. The tree construction carries the chosen object and all rigid names across an edge. The same proof permits a designated subset of names to vary by world. [Product construction](ModalEL/Product.lean) · [Tree construction](ModalEL/Tree.lean) · [OWL key semantics](https://www.w3.org/TR/owl2-direct-semantics/#Keys)

For one translated query, let `m` count modal occurrences in the normalized laws, actual facts and query, adding two when the query is necessary and there is at least one actual assertion. Let `n` be the number of rigid names. Equal fillers use their first slot in [the table](ModalEL/Source.lean). The algorithm has `T = 1 + m(1+n)` possible local tests and `F = 1 + T + n² + m(1+n)(m+n+mn)` possible facts. It makes at most `F²T` ordinary consistency calls. On a vocabulary of `k` class names, the verified hierarchy bound is `k²F²T`. The formal size bound also covers expansion of n-ary axioms and the full syntax tree of every generated query. [Finite counts](ModalEL/Finite.lean) · [Saturation](ModalEL/Algorithm.lean) · [Surface size bound](ModalEL/SurfaceBounds.lean)

The [native reasoner](../src/modal.rs) implements the direct variant in section 4.5 of the paper. With actual premises, a necessary inclusion gets a separate test for a reachable counterexample. The Lean bound above applies to the translated queries. The [native tests](../tests/pointed.rs) compare the two methods.

## Checked examples

The [point examples](ModalEL/PointedExamples.lean) verify the different answers for actual and necessary membership in [the Child and Adult ontology](../examples/actual.ttl). They also exhibit an object that exists only in another possible world. The key example starts with an actual possibility assertion and derives equality of two rigid individuals when singleton inclusions guarantee a common data value that triggers a key at an accessible world. The domain example exhibits a two-world countermodel with two objects in the evaluation world and one in another accessible possible world. A separate theorem proves the same inclusion under the constant-domain assumption. [Examples](ModalEL/Examples.lean)
