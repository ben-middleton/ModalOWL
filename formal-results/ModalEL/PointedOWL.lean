import ModalEL.PointedBounds

/-! The OWL input has a single axiom list. Separate actual class assertions
    before applying the world-by-world normalizer to the necessary laws. -/
namespace ModalEL.Pointed
variable {v : Vocabulary}

def holds (k : OWLAxiom v) {m d} (f : Frame (v.sig m) d) (w : f.World) : Prop :=
  match k with
  | .classMember a c => c.eval f w ((f.loc w).name a)
  | _ => ∀ u, f.acc w u → k.trueAt f u

def Consequence (premises : List (OWLAxiom v)) (conclusion : OWLAxiom v) {m}
    (d : DataMap (v.sig m)) :=
  ∀ (f : Frame _ d) w, (∀ k ∈ premises, holds k f w) → holds conclusion f w

/-- Internal test with a shared interface for the decision procedure. -/
def OWLEntails (o : OWLSource v) (scope : Scope) {m} (d : DataMap (v.sig m)) :=
  ∀ (f : Frame _ d) w, (∀ k ∈ o.axioms, holds k f w) →
    scope.atWorld f w (fun u => ∀ x, o.lhs.eval f u x → o.rhs.eval f u x)

section Decisions
variable (ks : List (OWLAxiom v)) {m} (d : DataMap (v.sig m))

theorem subclass_test (x y : Expr v) :
    Consequence ks (.core (.sub x y)) d ↔ OWLEntails ⟨ks,x,y⟩ .necessary d := Iff.rfl

theorem instance_test (a : Individual v) (c : Expr v) :
    Consequence ks (.classMember a c) d ↔ OWLEntails ⟨ks,.nom a,c⟩ .here d := by
  simp [Consequence,holds,OWLEntails,Scope.atWorld,Expr.eval]

theorem satisfiability_test (c : Expr v) :
    (∃ f : Frame _ d, ∃ w, (∀ k ∈ ks, holds k f w) ∧ ∃ x, c.eval f w x) ↔
      ¬OWLEntails ⟨ks,c,.bot⟩ .here d := by
  simp [OWLEntails,Scope.atWorld,Expr.eval]

theorem consistency_test :
    (∃ f : Frame _ d, ∃ w, ∀ k ∈ ks, holds k f w) ↔ ¬OWLEntails ⟨ks,.top,.bot⟩ .here d := by
  rw [←satisfiability_test]
  constructor
  · rintro ⟨f,w,h⟩
    obtain ⟨x⟩ := f.inhabited w
    exact ⟨f,w,h,x,trivial⟩
  · rintro ⟨f,w,h,_⟩
    exact ⟨f,w,h⟩

end Decisions

def asActual : OWLAxiom v → Option (Assertion v)
  | .classMember (.inl a) c => some ⟨a,c⟩
  | _ => none

def laws (o : OWLSource v) := {o with axioms := o.axioms.filter (fun k => (asActual k).isNone)}
def assertions (o : OWLSource v) := o.axioms.filterMap asActual
def translate (o : OWLSource v) (scope) := reduce (laws o).normalize (assertions o) scope

private theorem separate (rigid : v.flexible = 0) (k : OWLAxiom v) {m d}
    (f : Frame (v.sig m) d) (w : f.World) :
    holds k f w ↔
      ((asActual k).isNone → ∀ u, f.acc w u → k.trueAt f u) ∧
      (∀ a, asActual k = some a → a.type.eval f w ((f.loc w).name (.inl a.subject))) := by
  cases k
  case classMember a c =>
    cases a with
    | inl a => simp [holds,asActual]
    | inr a =>
      have h : a.val < v.flexible := a.isLt
      omega
  all_goals simp [holds,asActual]

/-- Point truth on the imported OWL axioms, including class assertions in
    arbitrary order, agrees with the split and normalized input. -/
theorem split_correct (o : OWLSource v) (rigid : v.flexible = 0) {m d}
    (f : Frame (v.sig m) d) (w : f.World) :
    Models (laws o).normalize.axioms (assertions o) f w ↔ ∀ k ∈ o.axioms, holds k f w := by
  rw [surface_models]
  constructor
  · rintro ⟨necessary,actual⟩ k hk
    exact (separate rigid k f w).2 ⟨fun h u hu => necessary u hu k (List.mem_filter.mpr ⟨hk,h⟩),
      fun a ha => actual a (List.mem_filterMap.mpr ⟨k,hk,ha⟩)⟩
  · intro h
    constructor
    · intro u hu k hk
      obtain ⟨hk,none⟩ := List.mem_filter.mp hk
      exact ((separate rigid k f w).1 (h k hk)).1 none u hu
    · intro a ha
      obtain ⟨k,hk,ha⟩ := List.mem_filterMap.mp ha
      exact ((separate rigid k f w).1 (h k hk)).2 a ha

theorem owl_entails_iff (o : OWLSource v) (rigid : v.flexible = 0) (scope) {m}
    (d : DataMap (v.sig m)) :
    OWLEntails o scope d ↔ Entails (laws o).normalize (assertions o) scope d := by
  simp only [OWLEntails,Entails,split_correct o rigid]
  rfl

theorem translation_correct (o : OWLSource v) (rigid : v.flexible = 0) (scope) {m}
    (d : DataMap (v.sig m)) :
    OWLEntails o scope d ↔ ¬∃ f : Frame _ d, (translate o scope).counter f :=
  (owl_entails_iff o rigid scope d).trans (reduction _ _ scope d)

private def cost (ks : List (OWLAxiom v)) :=
  ((ks.flatMap OWLAxiom.normalize).map Statement.nodes).sum + (ks.flatMap OWLAxiom.normalize).length

private theorem split_cost (ks : List (OWLAxiom v)) :
    cost (ks.filter fun k => (asActual k).isNone) + actualNodes (ks.filterMap asActual)
      ≤ cost ks + 2 * ks.length := by
  induction ks with
  | nil => simp [cost,actualNodes]
  | cons k ks ih =>
    cases h : asActual k with
    | none =>
      simp [cost,h,sumAppend] at ih ⊢
      omega
    | some a =>
      cases k <;> simp only [asActual] at h <;> try contradiction
      case classMember b c =>
        cases b with
        | inr => contradiction
        | inl b =>
          obtain rfl := Option.some.inj h
          simp [actualNodes,cost,asActual,OWLAxiom.normalize,classAssertion,Statement.nodes,
            Expr.nodes] at ih ⊢
          omega

theorem translation_bound (o : OWLSource v) (scope) :
    (translate o scope).nodes ≤ normalizedBudget o.nodes + 2 * o.axioms.length + 12 := by
  apply Nat.le_trans (reduce_nodes ..)
  have normal := normalize_size o
  have split := split_cost o.axioms
  simp only [laws,assertions,Source.nodes,OWLSource.normalize,cost] at normal split ⊢
  omega

end ModalEL.Pointed
