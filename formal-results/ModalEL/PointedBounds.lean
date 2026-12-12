import ModalEL.Pointed

/-! Cost and profile preservation for pointed consequence. -/
namespace ModalEL.Pointed
variable {v : Vocabulary}

def actualNodes (A : List (Assertion v)) := (A.map fun a => a.type.nodes).sum + 5*A.length
def actualSlots (A : List (Assertion v)) := (A.map fun a => a.type.fillers.length).sum

private theorem guard_nodes (A : List (Assertion v)) : (guard A).nodes = actualNodes A + 1 := by
  induction A with
  | nil => rfl
  | cons a as ih => simp [guard,Expr.nodes,ih,actualNodes]; omega

private theorem guard_slots (A : List (Assertion v)) :
    (guard A).fillers.length = actualSlots A := by
  induction A with
  | nil => rfl
  | cons a as ih => simp [guard,Expr.fillers,ih,actualSlots]

theorem reduce_nodes (o : Source v) (A : List (Assertion v)) (scope) :
    (reduce o A scope).nodes ≤ o.nodes + actualNodes A + 12 := by
  cases A with
  | nil => simp only [reduce]; omega
  | cons a as =>
    cases scope <;> simp only [Source.nodes,reduce,probe,Expr.nodes,guard_nodes] <;> omega

theorem surface_bound (o : OWLSource v) (A : List (Assertion v)) (scope) :
    (reduce o.normalize A scope).nodes ≤ normalizedBudget o.nodes + actualNodes A + 12 :=
  Nat.le_trans (reduce_nodes ..) (Nat.add_le_add_right (Nat.add_le_add_right (normalize_size o) _) _)

def extraSlots (A : List (Assertion v)) (scope : Scope) : Nat :=
  match A, scope with
  | _ :: _, .necessary => 2
  | _, _ => 0

theorem reduce_slots (o : Source v) (A : List (Assertion v)) (scope) :
    (reduce o A scope).table.length = o.table.length + actualSlots A + extraSlots A scope := by
  cases A with
  | nil => cases scope <;> simp [reduce,extraSlots,actualSlots]
  | cons a as =>
    cases scope <;> simp only [Source.table,Source.expressions,reduce,List.flatMap_cons,
      List.length_append,Expr.fillers,guard_slots,probe,List.length_cons,List.length_nil,extraSlots] <;> omega

private theorem guard_safe (A : List (Assertion v)) (p) (ha : ∀ a ∈ A, a.type.safe p) :
    (guard A).safe p := by
  induction A with
  | nil => trivial
  | cons a as ih =>
    simp only [List.forall_mem_cons] at ha
    exact ⟨⟨trivial,ha.1⟩,ih ha.2⟩

theorem reduce_safe (o : Source v) (A : List (Assertion v)) (scope) (p)
    (ho : ∀ c ∈ o.expressions, c.safe p) (ha : ∀ a ∈ A, a.type.safe p) :
    ∀ c ∈ (reduce o A scope).expressions, c.safe p := by
  have g := guard_safe A p ha
  simp only [Source.expressions,List.forall_mem_cons,reduce_axioms] at ho ⊢
  cases A with
  | nil => exact ho
  | cons a as =>
    cases scope with
    | here => exact ⟨⟨g,ho.1⟩,ho.2⟩
    | necessary => exact ⟨⟨g,trivial,ho.1⟩,⟨trivial,ho.2.1⟩,ho.2.2⟩

theorem query_profile (o : Source v) (A : List (Assertion v)) (scope) (p : Role → Prop)
    (ho : ∀ c ∈ o.expressions, c.safe p) (ha : ∀ a ∈ A, a.type.safe p)
    (fs k q) (mem : q ∈ (requestsFor (reduce o A scope).compile fs k).queries) :
    (o.rangeOK → queryRangeOK (SingleAlphabet.exportQuery q)) ∧
    (o.expandedRangeOK → queryExpandedRangeOK (SingleAlphabet.exportQuery q)) := by
  have safe := reduce_safe o A scope p ho ha
  constructor
  · intro h
    have valid : (reduce o A scope).rangeOK := by simpa only [Source.rangeOK,reduce_axioms] using h
    exact export_literal_range q (range_condition_preserved _ valid p safe fs k q mem)
  · intro h
    have valid : (reduce o A scope).expandedRangeOK := by
      simpa only [Source.expandedRangeOK,reduce_axioms] using h
    exact export_expanded_range q (expanded_range_preserved _ valid p safe fs k q mem)

section Hierarchy
variable (laws : List (Statement v)) (A : List (Assertion v))

def pair (a b : Nat) : Source v := ⟨laws,.atom a,.atom b⟩

/-- All atomic pairs use the same number of proxy slots, although their
    two probe fillers can differ. -/
def pairSlots := (pair laws 0 0).table.length + actualSlots A + extraSlots A .necessary

theorem pair_length (a b : Nat) :
    (reduce (pair laws a b) A .necessary).table.length = pairSlots laws A := by
  rw [reduce_slots]
  rfl

private def compileTo (o : Source v) {m : Nat} (h : o.table.length = m) : Input (v.sig m) := by
  subst m
  exact o.compile

private theorem compileTo_correct (o : Source v) {m} (h : o.table.length = m)
    (d : DataMap (v.sig m)) {oracle} (ok : CorrectOnQueries d (compileTo o h) oracle) :
    (classifyPair (compileTo o h) oracle).1 = true ↔ ¬∃ f : Frame _ d, o.counter f := by
  subst m
  exact verification o d ok

def pairInput (a b : Nat) : Input (v.sig (pairSlots laws A)) :=
  compileTo _ (pair_length laws A a b)

def hierarchy (ids : List Nat) (oracle : List (Ax (v.sig (pairSlots laws A))) → Bool) :=
  (cross ids ids Prod.mk).filter fun (a,b) => (classifyPair (pairInput laws A a b) oracle).1

theorem hierarchy_correct (ids : List Nat) (d : DataMap (v.sig (pairSlots laws A))) {oracle}
    (ok : ∀ a ∈ ids, ∀ b ∈ ids, CorrectOnQueries d (pairInput laws A a b) oracle)
    (a b) : (a,b) ∈ hierarchy laws A ids oracle ↔ a ∈ ids ∧ b ∈ ids ∧
      Entails (pair laws a b) A .necessary d := by
  have correct (ha : a ∈ ids) (hb : b ∈ ids) :=
    (compileTo_correct _ (pair_length laws A a b) d (ok a ha b hb)).trans
      (reduction (pair laws a b) A .necessary d).symm
  simp only [hierarchy,List.mem_filter,mem_cross,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,ha,_,hb,rfl,rfl⟩,yes⟩
    exact ⟨ha,hb,(correct ha hb).1 yes⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨a,ha,b,hb,rfl,rfl⟩,(correct ha hb).2 h⟩

def hierarchyCalls (ids : List Nat) (oracle : List (Ax (v.sig (pairSlots laws A))) → Bool) :=
  ((cross ids ids Prod.mk).map fun (a,b) => (classifyPair (pairInput laws A a b) oracle).2).sum

theorem hierarchy_calls_bound (ids oracle) :
    let s := v.sig (pairSlots laws A)
    hierarchyCalls laws A ids oracle ≤ ids.length^2 * ((factCount s)^2 * testCount s) := by
  unfold hierarchyCalls
  rw [Nat.pow_two ids.length,←length_cross ids ids Prod.mk]
  apply sum_bound
  intro pair _
  exact classifyPair_calls _ _

end Hierarchy
end ModalEL.Pointed
