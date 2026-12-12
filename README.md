# ModalOWL

ModalOWL extends OWL 2 EL with an S4 possibility operator, `possible`. The reasoner determines whether one class expression is a subclass of another and computes the hierarchy of named classes. Classification remains polynomial in the size of the ontology.

A subclass axiom applies in every accessible possible world. The operator `possible` may occur on either side of the inclusion.

| Subclass axiom | Interpretation in each accessible possible world |
| --- | --- |
| `A SubClassOf B` | Every instance of `A` belongs to `B` in that world. |
| `A SubClassOf possible B` | Every instance of `A` belongs to `B` in some possible world accessible from that world. |
| `possible A SubClassOf B` | Every object in that world that could be an instance of `A` already belongs to `B` there. |

The project includes a Rust reasoner, a command-line interface for OWL documents, and a Protégé Desktop plugin. The [paper](formal-results/paper/adding-a-possibility-operator-to-el.pdf) and [Lean development](formal-results/README.md) describe the classification procedure and its formal basis.

## Subclass inference

The weather ontology, available in [Manchester syntax](examples/weather.omn) and [Turtle](examples/weather.ttl), contains three axioms relevant to classification.

```text
Storm SubClassOf WeatherEvent
ForecastedStorm SubClassOf possible Storm
PossibleWeatherEvent EquivalentTo possible WeatherEvent
```

The first axiom holds in every accessible possible world. Any such world in which an object is a storm also establishes that the object is a weather event. This gives the following inclusion.

```text
possible Storm SubClassOf possible WeatherEvent
```

Combining this inclusion with the second axiom and the definition of `PossibleWeatherEvent` yields the following entry in the inferred class hierarchy.

```text
ForecastedStorm SubClassOf PossibleWeatherEvent
```

The stronger inclusion `ForecastedStorm SubClassOf WeatherEvent` does not follow. A counterexample consists of a forecasted storm that is absent from the class `WeatherEvent` in one world and belongs to `Storm` in another world accessible from the first.

<a id="build-and-try-it"></a>

## Installation and classification

The build requires Cargo, Python 3, a JDK with support for `javac --release 11`, and Protégé Desktop 5.6.1 with its OWLAPI and HermiT bundles. The default Protégé location on macOS is `/Applications/Protégé.app/Contents`. For other installations, set `PROTEGE_HOME` to the directory containing `bundles/` and `plugins/`.

Run the build from the repository root.

```sh
python3 protege/build.py
```

The `subclass` command tests a single inclusion. The following queries reproduce the derivation above and test the stronger inclusion.

```sh
./modalowl subclass examples/weather.omn 'possible Storm' 'possible WeatherEvent'  # true
./modalowl subclass examples/weather.ttl ForecastedStorm PossibleWeatherEvent      # true
./modalowl subclass examples/weather.ttl ForecastedStorm WeatherEvent              # false
```

The `classify` command computes all entailed inclusions between named classes, including reflexive pairs and both directions of each equivalence.

```sh
./modalowl classify examples/weather.ttl
```

### Command-line reference

| Command | Result |
| --- | --- |
| `subclass FILE X Y` | Whether the ontology entails `X SubClassOf Y` |
| `classify FILE` | The inferred subclass relation on named classes |
| `consistent FILE` | Whether the ontology has a model |
| `satisfiable FILE C` | Whether `C` can have an instance at a world satisfying the ontology |
| `instance FILE a C` | Whether the ontology entails the class assertion `C(a)` |

Class expressions use Manchester syntax. Enclose arguments containing spaces or braces in shell quotes. For an ambiguous short name, supply the full IRI in angle brackets and quote the argument.

A `false` result for an entailment query indicates that a counterexample exists. For an inconsistent ontology, `consistent` returns `false` and the other commands return `inconsistent`.

## Classification in Protégé

1. Copy `protege/build/modalowl.jar` into the Protégé Desktop `plugins/` directory and restart Protégé. The bundle contains a native executable and requires a separate build for each operating system and CPU architecture.
2. Open the ontology using **File → Open…**. The plugin supports Manchester syntax, Turtle, and RDF/XML, including imports resolved through the ontology catalog.
3. Select **Reasoner → Modal OWL**, then **Reasoner → Start reasoner**. For the weather ontology, the inferred class hierarchy places `ForecastedStorm` under `PossibleWeatherEvent`.

In **Entities → Classes**, select a class and use **+** beside **SubClass Of** or **Equivalent To** to enter a class expression such as `possible Storm`. The standard **Class expression editor** recognizes `possible` and uses the current entity names and labels.

For an axiom with a complex subclass expression, enter the complete axiom in **General class axioms**, for example `possible Storm SubClassOf possible WeatherEvent`. Synchronize the reasoner after edits to update the inferred hierarchy.

## Profile and semantics

### Class expressions

ModalOWL adds one production to the [OWL 2 EL grammar](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL).

```text
ClassExpression ::= PossibilityOf(ClassExpression)
```

The operator may occur wherever the profile permits a class expression, including within another possibility, a property domain or range, an assertion, or a key. Two possibility expressions are structurally equivalent exactly when their operands are structurally equivalent.

In Manchester syntax, `possible` binds more tightly than `and`. Parentheses determine which conditions must hold in the same possible world.

| Expression | Interpretation at a world `w` |
| --- | --- |
| `possible A and B` | The object belongs to `B` at `w` and to `A` in some possible world accessible from `w`. |
| `possible (A and B)` | The object belongs to both classes in a single possible world accessible from `w`. |
| `possible A and possible B` | The object belongs to each class in some possible world accessible from `w`. The two worlds may differ. |

The RDF representation follows the [OWL blank-node mapping](https://www.w3.org/TR/owl2-mapping-to-rdf/) for unary class expressions. ModalOWL defines the predicate `http://www.w3.org/2002/07/owl#possibilityOf`. Each possibility expression has exactly one such triple, with the operand as its object.

```turtle
:ForecastedStorm rdfs:subClassOf [ a owl:Class ; owl:possibilityOf :Storm ] .
```

### Subclass axioms in S4

At a world `w`, the axiom `X SubClassOf Y` holds if, for every possible world `v` accessible from `w`, the extension of `X` at `v` is a subset of the extension of `Y` at `v`. An object belongs to `possible C` at `v` if the same object belongs to `C` in some possible world accessible from `v`.

Accessibility is reflexive and transitive. These conditions give rise to several useful classification rules.

| Rule | Consequence |
| --- | --- |
| Reflexivity | `C SubClassOf possible C` holds for every class expression `C`. |
| Transitivity | `possible possible C SubClassOf possible C` holds. Together with reflexivity, this gives equivalence. |
| Monotonicity of possibility | If `A SubClassOf B` holds, then `possible A SubClassOf possible B` holds. |

Each possible world has a nonempty object domain. Object domains and interpretations of classes and properties may vary across worlds. All worlds share a data domain. Individual names denote the same objects throughout the model, so `possible {a}` is equivalent to `{a}`. Distinct names may denote the same object.

An ontology is consistent if all its axioms, including imported axioms, hold together at some world in an S4 model. An axiom is entailed if it holds at every such world in every model. Class equivalence, disjointness, and property laws such as domains, ranges, and functionality apply in every accessible world. See [ABox semantics](#abox-semantics) for the scope of assertions about individuals.

### Profile restrictions and diagnostics

The [formal profile](formal-results/README.md) assumes a finite imports closure and retains the OWL 2 EL datatype and role simplicity restrictions. The polynomial classification bound requires every range inherited by the head of a property chain to be inherited by its last property. Equivalent object properties count as mutual subproperties in this check. [Section 4 of the paper](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=9) explains why a check limited to explicit subproperty axioms can miss a range.

For an ontology or query outside the profile, the CLI reports the first violation on standard error, leaves standard output empty, and exits with status 1. Protégé displays the same diagnostic when reasoning starts.

```text
Error: Ontology outside the Modal OWL profile.

Axiom: Storm SubClassOf not ForecastedStorm
Reason: Class negation is unsupported in OWL 2 EL.
Suggestion: Use DisjointClasses(Storm ForecastedStorm).
```

The reasoner leaves the ontology unchanged. A suggested revision may affect other entailments, particularly when it introduces a property range.

## ABox semantics

The **ABox** describes individual objects. ModalOWL evaluates all class assertions and all positive and negative property assertions together at one world, called the **actual world**. Imported assertions apply at that same world. The same facts may hold in other accessible worlds. Their assertion alone imposes no requirement on those worlds.

### Class assertions

In the [Child and Adult example](examples/actual.ttl) ([Manchester syntax](examples/actual.omn)), `:p a :Child .` says that `p` is a child at the actual world. The law `Child SubClassOf possible Adult` requires a world where that same individual is an adult. Since `Child` and `Adult` are disjoint, this must be another accessible world.

```sh
./modalowl instance examples/actual.omn p Child              # true
./modalowl instance examples/actual.omn p Adult              # false
./modalowl instance examples/actual.omn p 'possible Adult'   # true
./modalowl subclass examples/actual.omn '{p}' Child          # false
```

The last query asks whether `p` must be a child in **every accessible world**. Adding `{p} SubClassOf Child` to the example would make it inconsistent because the law would also apply in the world where `p` is an adult.

### Object and data property assertions

The [train example](examples/properties.omn) uses all four kinds of property assertion. Each entry in the Manchester `Facts:` list has `train` as its subject.

| Assertion | Manchester fact | Meaning at the actual world |
| --- | --- | --- |
| Positive object property | `:at :north` | The train is at North. |
| Negative object property | `not :at :south` | The train is absent from South. |
| Positive data property | `:platform 1` | The train has platform number 1. |
| Negative data property | `not :platform 2` | The train cannot have platform number 2 here. |

The train also has type `possible (AtSouth and (platform value 2))`. Both conditions must hold together in some accessible world. The negative facts exclude each condition at the actual world.

```sh
./modalowl consistent examples/properties.omn                                      # true
./modalowl instance examples/properties.omn train 'at value north'                  # true
./modalowl subclass examples/properties.omn '{train}' 'at value north'              # false
./modalowl satisfiable examples/properties.omn '{train} and (platform value 2)'     # false
./modalowl instance examples/properties.omn train 'possible (platform value 2)'     # true
```

Under the open-world assumption, a missing fact can be unknown. To check a positive assertion, use `instance` with a `value` restriction. To check a negative assertion, ask whether the individual could have that value at the actual world. A `false` answer to the `satisfiable` query above establishes the denial. A `false` answer to an `instance` query alone would leave that question open.

### Necessary facts and keys

Use a singleton class on the left of a subclass axiom to impose a requirement throughout the accessible worlds. For example, `{train} SubClassOf at value north` requires the train to be at North in every accessible world. The axiom `{train} and (platform value 2) SubClassOf owl:Nothing` forbids platform 2 throughout those worlds. Both requirements include the actual world by reflexivity.

**Keys remain necessary.** A key compares values within each accessible world. If two names satisfy a key's conditions in any one world, they denote the same object everywhere because names are rigid. Values asserted at the actual world need not be present together in another world. Individual equalities and inequalities also hold throughout the accessible worlds.

See the [formal semantics and query translation](formal-results/pointed-membership.md) for the precise entailment tests.

## Polynomial classification

### Subsumption tests

To test `X SubClassOf Y`, the reasoner introduces an object of type `X` and applies the completion rules. The inclusion follows if the rules derive `Y` for that object or lead to a contradiction. The [native protocol](src/protocol.rs) groups queries by subclass expression so that one completion can determine multiple superclasses.

The [modal algorithm](src/modal.rs) assigns a proxy to each modal subexpression. A requirement of the form `possible C` can activate a separate test for membership in `C`, either for an arbitrary object or for a named individual. Each test maintains a local completion graph. Results propagate back to the objects that required the possibility, and equalities between individual names propagate to every active test.

When the ontology contains actual assertions, a separate test represents the world satisfying those assertions. Only named objects must be shared with the subclass test. This permits a counterexample to an inclusion to involve an object absent from the actual world. [Section 4.5 of the paper](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=16) describes the direct algorithm.

### Completion and reuse

The Rust `Classifier` [indexes rules](src/rules.rs) once per batch. Each new label or edge triggers only the rules that use it. A [local completion graph](src/local.rs) contains the test object, the named objects, and at most one witness template per existential restriction on an object property. Each template records its incoming role and filler so that the reasoner can apply the appropriate ranges. The property-chain restriction covers derived edges.

The graph distinguishes self-loops from cycles between templates. Nominals and keys on named individuals can merge nodes. Data witnesses carry a finite datatype mask and an optional decoded literal value. Functional properties force compatible witnesses for the same subject to merge and expose contradictions between incompatible requirements.

Tests without rigid names can reuse results from other possible worlds across queries. After a consistency check, the [independence check](src/rules.rs) permits a query without names to run in a separate component when the ontology has no actual assertions, the universal role cannot connect components, and only nominal subjects can require expressions containing individual names.

### Complexity

For `m` modal subexpressions and `n` rigid names, the direct algorithm uses at most `2 + m(1+n)` tests. The additional test for actual assertions contributes at most `mn` transfers of named memberships beyond the usual `n² + m(1+n)(m+n+mn)` equality and transfer entries.

For `q` compiled expressions and `r` roles, each local graph contains O(q) nodes, O(q²) class labels, and O(rq²) edges. At most O(q) object merges occur. Between merges, each pass that changes the graph adds a fact. Property-chain evaluation composes sets of endpoints at each position, and each data-witness merge reduces the number of witnesses. Both the cost per pass and the number of passes are polynomial. Repeating the procedure for all named classes preserves the polynomial bound.

## OWLAPI integration

For full classification, the native reasoner receives a list of class identifiers and returns the entailed superclass identifiers for each class. The Java [hierarchy index](protege/src/main/java/org/modalowl/Hierarchy.java) stores both directions of the relation using sorted arrays for sparse rows and bitmaps for dense rows. Ontology changes invalidate cached classifications and types when they reach the reasoner.

The [OWLAPI adapter](protege/src/main/java/org/modalowl/ModalReasoner.java) supports the following operations.

| Method | Result |
| --- | --- |
| `isEntailed` | Entailment of subclass axioms, class assertions, and positive and negative object and data property assertions, including mixed batches |
| `getBottomClassNode`, `getUnsatisfiableClasses` | Classes necessarily equivalent to bottom |
| `isSatisfiable` | Satisfiability at a world satisfying the ontology |
| `getTypes`, `getInstances` | Entailed memberships, with direct results filtered using the class hierarchy |
| `getSameIndividuals` | Entailed identities |

The [plugin](protege/src/main/resources/plugin.xml) represents `possible` internally as an OWLAPI restriction with a reserved marker IRI. It hides the marker from the **Object properties** hierarchy and its Find results. OWLAPI handles parsing and profile checks. The [OWL compiler](protege/src/main/java/org/modalowl/Compiler.java) uses HermiT’s datatype library to decode literal values.

## Verification

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
python3 protege/build.py --test
python3 protege/build.py --test-ui  # requires a graphical session
```

The [Lean development](formal-results/README.md) verifies the modal reduction under the assumption of a correct ordinary consistency procedure. The [native tests](tests/subsumption.rs) exercise subsumption, classification, and equality inferred from keys. The [point semantics tests](tests/pointed.rs) compare the native algorithm with the [verified query translation](formal-results/ModalEL/Pointed.lean).

The [plugin tests](protege/src/test/java/org/modalowl) cover document round trips, imports, hierarchy edits, and malformed or out-of-profile inputs. The bundle test loads the extensions in Protégé’s Felix framework and classifies an ontology with the packaged executable. The graphical test exercises the standard ontology and axiom editors in all three supported formats.

The Rust crate has no external dependencies. Its executable reads the [normalized line-oriented protocol](src/protocol.rs) from standard input. The repository launcher `./modalowl` accepts OWL documents.
