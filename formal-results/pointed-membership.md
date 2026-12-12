# Actual assertions and necessary laws in ModalOWL

ModalOWL evaluates an ontology at a world. Class and property assertions describe that world. A subclass axiom constrains every accessible world. The [paper](paper/adding-a-possibility-operator-to-el.pdf#page=9) proves that each individual decision reduces to **one** query in an auxiliary logic with laws at every world. This note describes the translation, the computational bounds, and the direct implementation.

## Truth at a world

Use the paper's S4 models, with reflexive, transitive accessibility $R$, varying nonempty domains, and rigid, total individual names. Split a finite ontology into necessary laws $N$ and actual assertions $A$. Write $a^*$ for the object denoted by $a$. At a point $(M,w)$,

- Actual $C(a)$ means $a^* \in C^w$.
- Necessary $C(a)$ means $a^* \in C^u$ for all $u$ with $wRu$. Write this as $\{a\}\sqsubseteq C$.
- $X\sqsubseteq Y$ means $X^u\subseteq Y^u$ for **every** $u$ with $wRu$, both as a premise and as a conclusion.

A point satisfies the ontology when all of $A$ hold together at $w$ and every law in $N$ holds at each accessible world. Consistency means that such a point exists. Entailment of $p$ means that at every such point, $p$ is true **at that point**, using the truth clauses above. Worlds outside the part reachable from $w$ are unrestricted. The actual assertions include both signs of object and data property assertions. All remaining logical axiom forms, including keys, are necessary.

Reflexivity makes every necessary instance actual. An actual instance may also be necessary. It carries no requirement to lose membership elsewhere. Transitivity gives $X\sqsubseteq Y \Rightarrow \Diamond X\sqsubseteq\Diamond Y$ even when actual assertions are among the premises. No general box constructor is added to class expressions.

The [OWL adapter](../protege/src/main/java/org/modalowl/Compiler.java) separates `ClassAssertion(C a)` from `SubClassOf(ObjectOneOf(a) C)` **before** [normalization](ModalEL/PointedOWL.lean). The former is actual and the latter is necessary. For properties, let $V$ be `ObjectHasValue(r b)` or `DataHasValue(d l)`. The positive property assertion at $a$ is equivalent to $V(a)$. Its negative requires $a^*\notin V^w$. An unknown value need not be excluded. To check a negative assertion, test whether $\{a\}\sqcap V$ is unsatisfiable at the point. To require or forbid the value at every accessible world, use $\{a\}\sqsubseteq V$ or $\{a\}\sqcap V\sqsubseteq\bot$, respectively.

For example, let the laws be $\mathsf{Child}\sqcap\mathsf{Adult}\sqsubseteq\bot$ and $\mathsf{Child}\sqsubseteq\Diamond\mathsf{Adult}$. With actual $\mathsf{Child}(p)$ there is a model with two worlds $wRu$ and the reflexive edges. At $w$, $p$ is a child only. At $u$, $p$ is an adult only. Necessary $\mathsf{Child}(p)$ makes these laws inconsistent because $p$ would have to be both a child and an adult at $u$. [Checked models and proofs](ModalEL/PointedExamples.lean)

## One auxiliary all-worlds query

Use the combined signature of the laws, assertions and question. Keep all names, including those occurring only in assertions. First replace positive property assertions by actual has-value assertions. For negative assertions choose a single fresh class $L$. For each denied value at $a$, put $L(a)$ in $A$ and $\{a\}\sqcap L\sqcap V\sqsubseteq\bot$ in $N$. The nominal restricts this prohibition to its subject. Reflexivity enforces the denial at the point. Conversely, any original model can interpret $L$ as the full domain at the point and the empty set elsewhere. No original expression changes its interpretation.

Normalize only the resulting $N$ as global axioms. For $A = [C_i(a_i)]$, form the class expression

$$
H=\mathop{\sqcap}_i \exists U.(\{a_i\}\sqcap C_i),
\qquad H_{\varnothing}=\top.
$$

Here $U$ is `owl:topObjectProperty`. It relates every pair of objects in the same world. Thus $H^w$ is the whole local domain if every actual assertion is true there, and empty otherwise. The construction uses [OWL 2 EL class expressions](https://www.w3.org/TR/owl2-profiles/#OWL_2_EL) and the [direct semantics of the universal property](https://www.w3.org/TR/owl2-direct-semantics/#Interpretations).

Write $\models_g$ for the auxiliary all-worlds subsumption test. For the last two rows choose one fresh, world-dependent class name $Z$ and use the **same** $Z$ on both sides. Define

$$
B_Z(X)=\Diamond\exists U.(Z\sqcap X).
$$

| Question | Answer yes exactly when |
| --- | --- |
| Is the ontology consistent? | $N\not\models_g H\sqsubseteq\bot$ |
| Can $C$ have an instance at the evaluation world? | $N\not\models_g H\sqcap C\sqsubseteq\bot$ |
| Is $a$ an actual instance of $C$? | $N\models_g H\sqcap\{a\}\sqsubseteq C$ |
| Is $a$ a necessary instance of $C$? | $N\models_g H\sqcap B_Z(\{a\})\sqsubseteq B_Z(C)$ |
| Is $X$ a subclass of $Y$? | $N\models_g H\sqcap B_Z(X)\sqsubseteq B_Z(Y)$ |

With $A$ empty, omit $H$ and both $B_Z$ wrappers. This gives the original query even for a signature without individuals. The first two rows use the negation of the **answer**. All submitted class expressions are positive. In particular, actual nonemptiness of $C$ is different from failure of the necessary inclusion $C\sqsubseteq\bot$, which permits a witness at a successor.

### Why the last row works

**Forward.** In any global model of $N$, take an object satisfying $H\sqcap B_Z(X)$ at $w$. Then $(M,w)$ satisfies the ontology. Some accessible $u$ contains an object in $Z^u\cap X^u$. Necessary subsumption puts that same object in $Y^u$, so the same witnesses establish $B_Z(Y)$.

**Reverse.** Suppose $(M,w)$ satisfies the ontology but $wRu$ and some $z\in X^u$ is outside $Y^u$. Keep just the worlds reachable from $w$. Transitivity ensures that every successor of a retained world is retained, so induction preserves all original expressions, including nested diamonds. All remaining worlds satisfy $N$. Interpret the unused $Z$ at each retained $t$ by $\Delta_t\setminus Y^t$. This is a choice of interpretation in a countermodel. It requires no class negation in the language.

When $A$ is nonempty, any subject of an actual assertion gives an object present at both $w$ and $u$. At $w$ this object satisfies $H$ and can witness the diamond in $B_Z(X)$, since at $u$ it is $U$-related to $z$. No object satisfies $B_Z(Y)$. The global inclusion therefore fails. When $A$ is empty, the original inclusion fails directly at $u$ in the restricted model.

Two shortcuts would give wrong answers.

- Testing $H\sqcap X\sqsubseteq Y$ alone checks only worlds satisfying the actual facts. Even without any diamonds, actual $P(p)$ alone need not entail $\{p\}\sqsubseteq P$. At an accessible world $p$ can leave $P$. The old single-world argument still applies to the all-necessary fragment.
- Carrying the candidate $z$ itself through the diamond can miss an object present only at $u$. For example, actual $P(p)$ and the law $\exists U.(\{p\}\sqcap P)\sqsubseteq\{p\}$ force a singleton at $w$. A successor where $P$ is empty can contain another object. Thus $\top\sqsubseteq\{p\}$ fails. This is why the existential over $U$ goes **inside** the diamond. No fresh individual is introduced.

Actual facts can also affect necessary consequences. Given $P\sqcap\Diamond Q\sqsubseteq\bot$, actual $P(p)$ rules out $Q(p)$ at every accessible world. Hence $\{p\}\sqcap Q\sqsubseteq\bot$ follows, although the law alone allows $Q(p)$.

## Computational bounds

The initial encoding adds one guarded inclusion per denial. The full translation adds at most two class names ($L$ and $Z$) and no role, individual, range, chain or self restriction. After encoding, the extra query tree size is at most $12+\sum_i (5+|C_i|)$ nodes. It preserves both chain-range checks and the permitted roles for self restrictions.

The nominal-free fragment in section 3 of the paper has no individual assertions, so its single-classification procedure is unaffected. For the full language the bounds below apply to the questions in the table. The semantic definition of entailment by itself gives no time bound for additional query languages.

Count the rigid names $n$ and the diamond occurrences $m$ in the normalized laws, actual assertions and query together. Add **two** to $m$ for a necessary query with nonempty $A$. With these counts, the [existing bounds](README.md#following-the-proof) apply unchanged.

$$
T=1+m(1+n),\qquad F=1+T+n^2+m(1+n)(m+n+mn).
$$

A decision takes at most $F^2T$ ordinary consistency calls, each of polynomial size. Classification of $k$ requested atomic classes takes at most $k^2 F^2T$ calls. Both lists of entailed instances over a finite signature can likewise be obtained by testing each individual and class pair twice.

Under the paper's **expanded range check** (treat equivalent properties as mutual subproperties before checking), consistency, satisfiability at the point, either membership test and subsumption are **P-complete in combined complexity**. Classification is polynomial. Under the literal unexpanded check alone, the paper's EXPTIME-hard subsumption instances still apply with $A$ empty.

For the lower bounds use the [monotone circuit value problem](https://doi.org/10.1145/1008354.1008356). Give each gate a class. Put a start class $S$ below every true input. For OR put each input below the output, and for AND put their intersection below the output. For final gate $O$, $S\sqsubseteq O$ follows exactly for a true circuit. Adding actual $S(a)$ gives the same test for actual $O(a)$. Adding necessary $S(a)$ instead gives the test for necessary $O(a)$. In a false circuit, one object in $S$ and exactly the true gate classes gives a one-world countermodel. With $O\sqsubseteq\bot$, $S$ is satisfiable at the point exactly for a false circuit, equivalently the ontology with actual $S(a)$ is consistent. These are logspace constructions, and P is closed under complement.

## Check the example

After the [usual build](../README.md#build-and-try-it), run these commands from the repository root. Both [Turtle](../examples/actual.ttl) and [Manchester](../examples/actual.omn) encode the two laws and the actual assertion.

```sh
./modalowl consistent examples/actual.ttl                      # true
./modalowl instance examples/actual.ttl p Child               # true
./modalowl subclass examples/actual.ttl '{p}' Child           # false
./modalowl instance examples/actual.omn p 'possible Adult'  # true
./modalowl satisfiable examples/actual.omn '{p} and Adult'  # false
./modalowl subclass examples/actual.omn '{p} and Adult' owl:Nothing  # false
```

The last two answers use different worlds. Disjointness prevents `p` from being an adult at any point satisfying the actual assertion. The possibility axiom requires a possible world in which `p` is an adult.

## Native implementation

The [Rust implementation](../src/modal.rs) uses the direct variant in [section 4.5](paper/adding-a-possibility-operator-to-el.pdf#page=16). Actual assertions seed only the evaluation test. A necessary query with actual premises seeds a separate test at a reachable world with the candidate subclass. The tests share rigid names and propagate equalities. A possibility on a named object in the second test is also true at the first by transitivity. No other identity across this edge is required. The second point may be new. When $A$ is empty, one initial test suffices.

The [OWL adapter](../protege/src/main/java/org/modalowl/Compiler.java) emits `actual` for class assertions, positive has-value facts and private marker memberships. It emits `sub` for inclusions, including the guarded denials. The [native protocol](../src/protocol.rs) reserves IDs `0` and `1` for top and bottom. Successive `def` lines allocate concept IDs starting at `2`. This complete batch encodes the example with `p`, `Child` and `Adult` at IDs 2, 3 and 4.

```text
def nom
def atom
def atom
def possible 4
def and 3 4
sub 6 1
sub 3 5
actual 2 3
consistent
instance 2 3
query 2 3
instance 2 5
```

The answers in order are `true`, `true`, `false` and `true`. Replacing `actual 2 3` with `sub 2 3` makes the ontology inconsistent. The native Boolean entailment operations are then vacuously true. OWLAPI signals an inconsistent ontology, and CLI entailment commands print `inconsistent`.

## Verification scope

[PointedOWL.lean](ModalEL/PointedOWL.lean) proves that splitting one OWL axiom list before normalization implements the truth clauses for rigid names. [Pointed.lean](ModalEL/Pointed.lean) proves the semantic reduction. [PointedBounds.lean](ModalEL/PointedBounds.lean) proves size, profile and hierarchy results. [`pointed_profile_ordinary`](ModalEL.lean) composes the translation with the classifier, assuming a correct ordinary consistency procedure. [Run the audit and kernel replay](README.md#reproduce-the-verification).

The ordinary procedure's running time, the circuit lower bounds and the direct two-test variant are mathematical arguments in the paper. [Executable comparisons](../tests/pointed.rs) check the direct implementation against the translated queries.
