# ModalOWL

ModalOWL extends OWL 2 EL with S4 possibility. It includes a Rust class-subsumption engine, a command-line OWL document reader, and a Protégé Desktop plugin. For example, if every storm is a weather event, then `possible Storm` is a subclass of `possible WeatherEvent`. A forecasted storm is a possible weather event even in a world with no storms.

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

The arguments to `subclass` are the candidate subclass followed by the candidate superclass. Both accept Manchester class expressions. Use a full IRI in angle brackets when a short name is ambiguous. `classify` prints entailed named-class inclusions, including equivalences and reflexive pairs. An inconsistent ontology produces `inconsistent`. The two example documents describe the same ontology. [Manchester example](examples/weather.omn) · [Turtle example](examples/weather.ttl)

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
5. Save in Manchester, Turtle, or RDF/XML to exchange the modal syntax.

The plugin exposes ontology consistency, satisfiability, subclass entailment, equivalent classes, and the direct or transitive inferred class hierarchy through OWLAPI. Internally it carries the unary expression in an OWLAPI restriction with a reserved marker IRI. The plugin hides this property in the **Object properties** hierarchy and its Find results. The class-expression fields use Protégé’s current entity names and labels. The editor highlights `possible` like `and` and `not` as you type and when you reopen an axiom. [Plugin entry points](protege/src/main/resources/plugin.xml)

## Profile and semantics

Start with the finite imports closure of an OWL 2 EL ontology. The additional abstract production is `ClassExpression ::= PossibilityOf(ClassExpression)`. It can occur wherever the grammar accepts a class expression, including inside another possibility, a property domain or range, an assertion, or a key. The usual datatype and role simplicity restrictions apply. Structural equivalence of two possibility expressions is structural equivalence of their operands. [OWL 2 EL specification](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL) · [Formal profile](formal-results/README.md)

For the polynomial-time guarantee, check property-chain ranges with equivalent object properties treated as mutual subproperties. Every range inherited by the head of a chain must also be inherited by its last property. [Section 4 of the paper](formal-results/paper/adding-a-possibility-operator-to-el.pdf#page=9) explains why checking only explicit subproperty axioms can miss a range.

In Manchester syntax the keyword is **`possible`**. It binds to one operand before `and`, so `possible A and B` means `(possible A) and B`. Write `possible (A and B)` for a joint possibility. The RDF mapping follows the unary blank-node pattern of `owl:complementOf`, with exactly one `owl:possibilityOf` triple whose object is the RDF translation of the operand. The predicate IRI is `http://www.w3.org/2002/07/owl#possibilityOf`, a vocabulary extension defined by this project. [OWL class-expression mapping](https://www.w3.org/TR/owl2-mapping-to-rdf/)

```turtle
:ForecastedStorm rdfs:subClassOf [ a owl:Class ; owl:possibilityOf :Storm ] .
```

Worlds have nonempty, possibly different object domains and share one data domain. Class and property interpretations can vary by world. Individual names denote the same objects at every world, and distinct names may denote the same object. Every axiom holds at every world. An object in world `w` satisfies `possible C` exactly when that same object belongs to `C` in some world accessible from `w`. Accessibility is reflexive and transitive. Consequently `C` entails `possible C`, nested possibilities collapse, and `possible {a}` is equivalent to `{a}`. [Paper, section 4](formal-results/paper/adding-a-possibility-operator-to-el.pdf)

## Polynomial classification

The Rust engine gives each modal subexpression a proxy. It starts a local test with a point in the candidate subclass. A possible filler can activate a successor test at an arbitrary point or at a particular rigid name. Each active test retains its completion graph. It forwards new proxy memberships and point-to-name identifications to the points that activated it, and propagates name equalities to every active test. A clash makes the candidate subclass unsatisfiable. Otherwise, the final root labels give its superclasses. [Modal saturation](src/modal.rs) · [Formal saturation rules](formal-results/ModalEL/Algorithm.lean)

The Rust `Classifier` indexes the rules once for a batch. Each new label or edge triggers only the rules that use it. The completion graph keeps one point, the rigid names, and at most one witness template per object existential expression. A template retains its incoming role and filler. This lets role ranges distinguish witnesses, and the EL chain-range restriction covers derived edges. Genuine self-loops are tracked separately from cycles between templates. Nominals and named keys can merge nodes. Data witnesses carry a finite datatype mask and an optional decoded literal value. Functionality merges compatible witnesses for one subject and exposes clashes between incompatible requirements. [Rule indices](src/rules.rs) · [Local completion](src/local.rs)

Tests without rigid names can reuse completed successor observations across queries. When the universal role cannot connect components and only nominal subjects can require expressions containing individual names, a name-free query can use a separate component after a global consistency check. The classifier keeps named tests for queries that mention individuals. [Independence check](src/rules.rs)

The CLI and Protégé batch Boolean queries by left-hand side. Full classification sends one list of class identifiers and returns the entailed identifiers in each row. The Java adapter indexes both directions, using sorted arrays for sparse rows and bitmaps for dense rows. Ontology changes invalidate the cached classification when they reach the reasoner. [Hierarchy index](protege/src/main/java/org/modalowl/Hierarchy.java) · [OWLAPI adapter](protege/src/main/java/org/modalowl/ModalReasoner.java)

With `m` modal subexpressions and `n` rigid names there are at most `1 + m(1+n)` tests. Each effective modal round activates a test or adds a common inclusion. There are at most `n² + m(1+n)(m+n+mn)` equality and transfer entries. Within one local test with `q` compiled expressions and `r` mentioned roles, there are O(q) nodes, O(q²) class labels, and O(rq²) edges. Between object merges a changing pass adds a fact. There are at most O(q) object merges. Chain evaluation composes sets of endpoints at each position, and data-witness merges decrease the witness count. Each pass and the number of passes are polynomial in the finite input. Repeating classification for the input class names preserves the polynomial bound.

The Lean development verifies the modal reduction under its ordinary-consistency premise. The Rust implementation and the OWL document adapters are covered by executable tests. OWLAPI handles document parsing and profile checks. HermiT’s datatype library decodes concrete literal values in the Java adapter. [Verification scope](formal-results/README.md) · [OWL compiler](protege/src/main/java/org/modalowl/Compiler.java)

## Verification

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
python3 protege/build.py --test
python3 protege/build.py --test-ui  # requires a graphical session
```

The integration tests exercise document round trips, imports, edited hierarchies, malformed and out-of-profile inputs, and equality from a key at a successor world. The bundle test loads the extension classes in Protégé’s Felix framework and classifies an ontology with the packaged executable. The graphical test exercises Protégé’s standard Open, Save, and Reload operations for all three formats, a catalog-mapped import, and modal expressions entered through the standard axiom editors. The Rust crate itself has no external dependencies. Its executable accepts the normalized, line-oriented representation on standard input. The repository launcher accepts OWL documents. [Native tests](tests/subsumption.rs) · [Plugin tests](protege/src/test/java/org/modalowl) · [Native protocol](src/protocol.rs)
