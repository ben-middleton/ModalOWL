# ModalOWL

ModalOWL extends OWL 2 EL with S4 possibility and distinguishes **actual instance assertions** from **necessary subclass axioms**. It includes a Rust reasoner, an OWL document CLI and a Protégé Desktop plugin. For instance, `p` can be a person now even though `p` could cease to be one.

## Build and try it

Use Cargo, Python 3, a JDK with `javac --release 11` support, and the Protégé Desktop 5.6.1 distribution with its HermiT bundle. The build uses the installed OWLAPI and packages a native executable for the build machine. On macOS it looks in `/Applications/Protégé.app/Contents`. Elsewhere, set `PROTEGE_HOME` to the directory containing `bundles/` and `plugins/`.

```sh
python3 protege/build.py
./modalowl subclass examples/weather.omn ForecastedStorm PossibleWeatherEvent
# true
./modalowl subclass examples/weather.ttl ForecastedStorm WeatherEvent
# false
./modalowl subclass examples/weather.ttl ForecastedStorm 'possible possible WeatherEvent'
# true
./modalowl classify examples/weather.ttl
```

Try [the Person and Building example](examples/actual.ttl), also available in [Manchester syntax](examples/actual.omn). Everyone who is a person could be a building, and nothing can be both at one world. The actual instance assertion `:p a :Person .` places `p` in `Person` at the evaluation world. A successor can have `p` in `Building` without retaining `Person`.

```sh
./modalowl consistent examples/actual.ttl                         # true
./modalowl instance examples/actual.ttl p Person                  # true
./modalowl instance examples/actual.ttl p 'possible Building'     # true
./modalowl instance examples/actual.ttl p Building                # false
./modalowl subclass examples/actual.ttl '{p}' Person              # false
./modalowl satisfiable examples/actual.ttl '{p} and Building'     # false
./modalowl subclass examples/actual.ttl '{p} and Building' owl:Nothing  # false
```

| Command | Question |
| --- | --- |
| `consistent FILE` | Is there a point satisfying the ontology? |
| `instance FILE a C` | At every satisfying point, does `a` belong to `C` there? |
| `satisfiable FILE C` | Does `C` have an instance at some satisfying point? |
| `subclass FILE X Y` | At every satisfying point, is every `X` a `Y` throughout the accessible worlds? |
| `classify FILE` | Which necessary inclusions hold between named classes, including equivalences and reflexive pairs? |

Use Manchester class expressions and quote shell arguments containing spaces or braces. Use a full IRI in angle brackets for an ambiguous short name. To test **necessary membership**, use `subclass FILE '{a}' C`. For an inconsistent ontology, `consistent` prints `false` and the other commands print `inconsistent`. A false entailment answer means that a counterexample is possible.

The [Manchester](examples/weather.omn) and [Turtle](examples/weather.ttl) weather examples illustrate classification with no individual assertions.

If an ontology or query falls outside the profile, the CLI reports the first violation on standard error, exits with status 1 and leaves standard output empty. Protégé shows the same diagnosis when reasoning starts. For example, a negative superclass can be expressed using disjointness.

```text
Error: Ontology outside the Modal OWL profile.

Axiom: Storm SubClassOf not ForecastedStorm
Reason: Class negation is unsupported in OWL 2 EL.
Suggestion: Use DisjointClasses(Storm ForecastedStorm).
```

Suggestions leave the ontology unchanged. Check the intended meaning before applying them, especially when adding a property range.

## Use in Protégé

1. Copy `protege/build/modalowl.jar` into the `plugins/` directory of Protégé Desktop and restart it. Build on each target OS and CPU architecture.
2. Choose **File → Open…** and select a Manchester, Turtle, or RDF/XML ontology. Protégé recognizes modal expressions in the document and its imports, including imports mapped through the ontology catalog.
3. Select **Reasoner → Modal OWL**, then **Reasoner → Start reasoner**. In the weather example, the inferred hierarchy places `ForecastedStorm` under `PossibleWeatherEvent`. Synchronize the reasoner after edits.
4. To define an axiom, select a class in **Entities → Classes** and click **+** beside **SubClass Of** or **Equivalent To**. In the standard **Class expression editor**, type `possible Storm` and click **OK**. Use parentheses for a compound operand, such as `possible (Storm and WeatherEvent)`. The **General class axioms** editor also accepts complete axioms such as `possible Storm SubClassOf possible WeatherEvent`.
5. For an **actual instance**, open **Individuals**, select the individual and add a class expression under **Types**. For **necessary membership**, use **General class axioms** to enter `{p} SubClassOf Person`. Synchronize after editing. The inferred types show actual memberships. The class hierarchy shows necessary inclusions.
6. Save in Manchester, Turtle, or RDF/XML. In Manchester, the writer preserves singleton inclusions using `SuperClassOf: {p}` under a named superclass. For a complex superclass it supports an anonymous class frame such as `Class: {p} SubClassOf: possible Building`. Use ModalOWL to reopen this extension.

OWLAPI supports `isEntailed` for both `ClassAssertion` and `SubClassOf`, including mixed batches. `getTypes` and `getInstances` return actual memberships. Direct results use the necessary hierarchy to remove strictly more general types. `getSameIndividuals` reports entailed identities. `isSatisfiable` checks the evaluation world. `getBottomClassNode` and `getUnsatisfiableClasses` return the classes necessarily equivalent to bottom. A class can be empty at every satisfying point but inhabited at a successor.

The plugin carries the unary expression in an OWLAPI restriction with a reserved marker IRI. The plugin hides this property in the **Object properties** hierarchy and its Find results. The class-expression fields use Protégé’s current entity names and labels. The editor highlights `possible` like `and` and `not` as you type and when you reopen an axiom. [Plugin entry points](protege/src/main/resources/plugin.xml)

## Profile and semantics

Start with the finite imports closure of an OWL 2 EL ontology. The additional abstract production is `ClassExpression ::= PossibilityOf(ClassExpression)`. It can occur wherever the grammar accepts a class expression, including inside another possibility, a property domain or range, an assertion, or a key. The usual datatype and role simplicity restrictions apply. Structural equivalence of two possibility expressions is structural equivalence of their operands. [OWL 2 EL specification](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL) · [Formal profile](formal-results/README.md)

For the polynomial-time guarantee, check property-chain ranges with equivalent object properties treated as mutual subproperties. Every range inherited by the head of a chain must also be inherited by its last property. [Section 4 of the paper](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=9) explains why checking only explicit subproperty axioms can miss a range.

In Manchester syntax the keyword is **`possible`**. It binds to one operand before `and`, so `possible A and B` means `(possible A) and B`. Write `possible (A and B)` for a joint possibility. The RDF mapping follows the unary blank-node pattern of `owl:complementOf`, with exactly one `owl:possibilityOf` triple whose object is the RDF translation of the operand. The predicate IRI is `http://www.w3.org/2002/07/owl#possibilityOf`, a vocabulary extension defined by this project. [OWL class-expression mapping](https://www.w3.org/TR/owl2-mapping-to-rdf/)

```turtle
:ForecastedStorm rdfs:subClassOf [ a owl:Class ; owl:possibilityOf :Storm ] .
```

Worlds have nonempty, possibly different object domains and share one data domain. Class and property interpretations can vary by world. Individual names denote the same objects at every world, and distinct names may denote the same object. An object at `w` satisfies `possible C` when that same object belongs to `C` at some world accessible from `w`. Accessibility is reflexive and transitive. Consequently `C` entails `possible C`, nested possibilities collapse, and `possible {a}` is equivalent to `{a}`.

An ontology is consistent if there is an S4 model with **one world where all its axioms hold together**, including imported axioms. It entails a statement if that statement holds at every such point. The truth conditions depend on the axiom.

- A class assertion `ClassAssertion(C a)` means **actual membership** of `a` in `C` at the point of evaluation. Membership elsewhere is left open. An actual instance can also be necessary.
- A subclass axiom `SubClassOf(X Y)` requires the inclusion at every accessible world, including the evaluation world. This applies to conclusions as well as premises. The singleton inclusion `SubClassOf(ObjectOneOf(a) C)` means **necessary membership**.
- Equivalent and disjoint classes, property axioms, property assertions, keys and individual equalities and inequalities retain their necessary reading. To require an edge only at the point, assert the class expression `r value b` as a type of `a`. The ordinary property assertion `r(a,b)` is necessary.

**Migrating an ontology.** Older versions treated every class assertion as necessary. To preserve that meaning, replace the class assertion by a singleton subclass axiom. For example, replace `:p a :Person .` with the following, keeping the declaration of `:p`.

```turtle
[ a owl:Class ; owl:oneOf ( :p ) ] rdfs:subClassOf :Person .
```

This change makes the Person and Building example inconsistent. The required building witness would still be a person. Converters must keep the two OWL axiom forms distinct. [Point semantics and proof](formal-results/pointed-membership.md) · [Paper, section 4](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=9)

## Polynomial classification

The Rust engine starts one evaluation test with all actual instance assertions. Its completed labels on the named objects answer actual type and instance queries. To test satisfiability it also seeds a point with the requested class. For a necessary inclusion with actual premises, it places the candidate subclass in a separate accessible test. Only the rigid names have to be shared across this edge. A witness in the second test can be absent from the evaluation world. The superclass labels are read at that witness. When there are no actual premises, the subclass test alone suffices.

Each modal subexpression has a proxy. Requiring a possibility can activate another test at an arbitrary object or at a particular name. Each active test retains its completion graph. Proxy memberships travel back to the objects that required the possibility, and name equalities propagate to every active test. On the extra edge for a subclass query, only named observations travel back. [Native saturation](src/modal.rs) · [Direct algorithm, section 4.5](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=16)

The Rust `Classifier` indexes the rules once for a batch. Each new label or edge triggers only the rules that use it. The completion graph keeps one point, the rigid names, and at most one witness template per object existential expression. A template retains its incoming role and filler. This lets role ranges distinguish witnesses, and the EL chain-range restriction covers derived edges. Genuine self-loops are tracked separately from cycles between templates. Nominals and named keys can merge nodes. Data witnesses carry a finite datatype mask and an optional decoded literal value. Functionality merges compatible witnesses for one subject and exposes clashes between incompatible requirements. [Rule indices](src/rules.rs) · [Local completion](src/local.rs)

Tests without rigid names can reuse completed successor observations across queries. With no actual assertions, when the universal role cannot connect components and only nominal subjects can require expressions containing individual names, a name-free query can use a separate component after a consistency check. The classifier keeps named tests for queries that mention individuals. [Independence check](src/rules.rs)

The native protocol groups subclass queries by left-hand side and answers all actual instance checks from one evaluation test. Full classification sends one list of class identifiers and returns the entailed identifiers in each row. The Java adapter indexes both directions, using sorted arrays for sparse rows and bitmaps for dense rows. Ontology changes invalidate the cached types and classification when they reach the reasoner. [Hierarchy index](protege/src/main/java/org/modalowl/Hierarchy.java) · [OWLAPI adapter](protege/src/main/java/org/modalowl/ModalReasoner.java)

With `m` modal subexpressions and `n` rigid names, the direct algorithm uses at most `2 + m(1+n)` tests. The extra test contributes at most `mn` transfers of named memberships in addition to the usual `n² + m(1+n)(m+n+mn)` equality and transfer entries. Within one local test with `q` compiled expressions and `r` mentioned roles, there are O(q) nodes, O(q²) class labels, and O(rq²) edges. Between object merges a changing pass adds a fact. There are at most O(q) object merges. Chain evaluation composes sets of endpoints at each position, and data-witness merges decrease the witness count. Each pass and the number of passes are polynomial in the finite input. Repeating classification for the input class names preserves the polynomial bound.

The Lean development verifies the modal reduction under its ordinary-consistency premise. The Rust implementation and the OWL document adapters are covered by executable tests. OWLAPI handles document parsing and profile checks. HermiT’s datatype library decodes concrete literal values in the Java adapter. [Verification scope](formal-results/README.md) · [OWL compiler](protege/src/main/java/org/modalowl/Compiler.java)

## Verification

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
python3 protege/build.py --test
python3 protege/build.py --test-ui  # requires a graphical session
```

The [point semantics tests](tests/pointed.rs) compare the direct native algorithm with the [verified query translation](formal-results/ModalEL/Pointed.lean). The integration tests exercise document round trips, imports, edited hierarchies, malformed and out-of-profile inputs, and equality from a key at a successor world. The bundle test loads the extension classes in Protégé’s Felix framework and classifies an ontology with the packaged executable. The graphical test exercises Protégé’s standard Open, Save, and Reload operations for all three formats, a catalog-mapped import, and actual types and necessary singleton inclusions entered through the standard axiom editors. The Rust crate itself has no external dependencies. Its executable accepts the normalized, line-oriented representation on standard input. The repository launcher accepts OWL documents. [Native tests](tests/subsumption.rs) · [Plugin tests](protege/src/test/java/org/modalowl) · [Native protocol](src/protocol.rs)
