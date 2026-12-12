import ModalEL.PointedBounds

/-! The OWL input has a single axiom list. Separate class and property assertions
    before applying the world-by-world normalizer to the necessary laws. -/
namespace ModalEL.Pointed
variable {v : Vocabulary}

def holds (k : OWLAxiom v) {m d} (f : Frame (v.sig m) d) (w : f.World) : Prop :=
  match k with
  | .classMember .. | .objectAssertion .. | .dataAssertion ..
  | .negativeObjectAssertion .. | .negativeDataAssertion .. => k.trueAt f w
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
  simp [Consequence,holds,OWLAxiom.trueAt,OWLEntails,Scope.atWorld,Expr.eval]

theorem object_test (a b : Individual v) (r : Role) :
    Consequence ks (.objectAssertion a r b) d ↔
      OWLEntails ⟨ks,.nom a,hasObjectValue r b⟩ .here d := by
  rw [←instance_test]
  simp [Consequence,holds,OWLAxiom.trueAt,hasObjectValue_eval]

theorem data_test (a : Individual v) (r : DRole) (l : Literal v) :
    Consequence ks (.dataAssertion a r l) d ↔
      OWLEntails ⟨ks,.nom a,hasDataValue r l⟩ .here d := by
  rw [←instance_test]
  simp [Consequence,holds,OWLAxiom.trueAt,hasDataValue_eval]

theorem negative_object_test (a b : Individual v) (r : Role) :
    Consequence ks (.negativeObjectAssertion a r b) d ↔
      OWLEntails ⟨ks,.conj (.nom a) (hasObjectValue r b),.bot⟩ .here d := by
  simp [Consequence,holds,OWLAxiom.trueAt,OWLEntails,Scope.atWorld,Expr.eval,hasObjectValue_eval]

theorem negative_data_test (a : Individual v) (r : DRole) (l : Literal v) :
    Consequence ks (.negativeDataAssertion a r l) d ↔
      OWLEntails ⟨ks,.conj (.nom a) (hasDataValue r l),.bot⟩ .here d := by
  simp [Consequence,holds,OWLAxiom.trueAt,OWLEntails,Scope.atWorld,Expr.eval,hasDataValue_eval]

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

/-- A single private class marks the subjects of denied edges at the point.
    The nominal in each guard keeps the denials subject-specific. -/
def splitAxiom (i : Nat) (k : OWLAxiom v) : List (Statement v) × Option (Assertion v) :=
  match k with
  | .classMember (.inl a) c => ([],some ⟨a,c⟩)
  | .objectAssertion (.inl a) r b => ([],some ⟨a,hasObjectValue r b⟩)
  | .dataAssertion (.inl a) r l => ([],some ⟨a,hasDataValue r l⟩)
  | .negativeObjectAssertion (.inl a) r b =>
    ([forbidAssertion (.inl a) (.conj (.atom i) (hasObjectValue r b))],some ⟨a,.atom i⟩)
  | .negativeDataAssertion (.inl a) r l =>
    ([forbidAssertion (.inl a) (.conj (.atom i) (hasDataValue r l))],some ⟨a,.atom i⟩)
  | _ => (k.normalize,none)

def marker (o : OWLSource v) := fresh o.normalize []
def laws (o : OWLSource v) : Source v :=
  ⟨o.axioms.flatMap (fun k => (splitAxiom (marker o) k).1),o.lhs,o.rhs⟩
def assertions (o : OWLSource v) := o.axioms.filterMap fun k => (splitAxiom (marker o) k).2
def translate (o : OWLSource v) (scope) := reduce (laws o) (assertions o) scope

private def Encoded (i : Nat) (k : OWLAxiom v) {m d} (f : Frame (v.sig m) d) (w : f.World) :=
  (∀ u, f.acc w u → ∀ s ∈ (splitAxiom i k).1, s.trueAt f u) ∧
  (∀ a, (splitAxiom i k).2 = some a → a.type.eval f w ((f.loc w).name (.inl a.subject)))

private theorem separate (rigid : v.flexible = 0) (i : Nat) (k : OWLAxiom v) {m d}
    (f : Frame (v.sig m) d) (w : f.World) :
    (Encoded i k f w → holds k f w) ∧
    ((∀ u x, (f.loc u).atom i x ↔ u = w) → holds k f w → Encoded i k f w) := by
  cases k
  case' classMember a _ | objectAssertion a _ _ | dataAssertion a _ _
      | negativeObjectAssertion a _ _ | negativeDataAssertion a _ _ =>
    cases a
    case inr b =>
      have h : b.val < v.flexible := b.isLt
      omega
  all_goals try solve | simp [Encoded,splitAxiom,holds,normalize_correct]
  all_goals simp [Encoded,splitAxiom,holds,OWLAxiom.trueAt,forbidAssertion,Statement.trueAt,
    Expr.eval,hasObjectValue_eval,hasDataValue_eval]
  all_goals
    refine ⟨fun law => law w (f.refl w),fun h no => ⟨?_,(h w _).2 rfl⟩⟩
    intro u _ hu
    obtain rfl := (h u _).1 hu
    exact no

/-- The split implies the original axioms in every interpretation. Conversely
    it suffices to mark exactly the evaluation world. -/
theorem split_correct (o : OWLSource v) (rigid : v.flexible = 0) {m d}
    (f : Frame (v.sig m) d) (w : f.World) :
    let M := Models (laws o).axioms (assertions o) f w
    let H := ∀ k ∈ o.axioms, holds k f w
    (M → H) ∧ ((∀ u x, (f.loc u).atom (marker o) x ↔ u = w) → H → M) := by
  constructor
  · rintro ⟨necessary,actual⟩ k hk
    exact (separate rigid (marker o) k f w).1
      ⟨fun u hu s hs => necessary u hu s (List.mem_flatMap.mpr ⟨k,hk,hs⟩),
       fun a ha => actual a (List.mem_filterMap.mpr ⟨k,hk,ha⟩)⟩
  · intro tag h
    constructor
    · intro u hu s hs
      obtain ⟨k,hk,hs⟩ := List.mem_flatMap.mp hs
      exact ((separate rigid (marker o) k f w).2 tag (h k hk)).1 u hu s hs
    · intro a ha
      obtain ⟨k,hk,ha⟩ := List.mem_filterMap.mp ha
      exact ((separate rigid (marker o) k f w).2 tag (h k hk)).2 a ha

theorem owl_entails_iff (o : OWLSource v) (rigid : v.flexible = 0) (scope) {m}
    (d : DataMap (v.sig m)) :
    OWLEntails o scope d ↔ Entails (laws o) (assertions o) scope d := by
  constructor
  · exact fun h f w ok => h f w ((split_correct o rigid f w).1 ok)
  intro h f w ok
  let tag := fun (u : f.World) (_ : (f.loc u).Obj) => u = w
  let g := cone f w (marker o) tag
  let root : g.World := ⟨w,f.refl w⟩
  have marked (u : g.World) (x) : (g.loc u).atom (marker o) x ↔ u = root := by
    simp [g,cone,tag,root,Subtype.ext_iff]
  have preserve (k) (hk : k ∈ o.axioms) (u : g.World) (yes : k.trueAt f u.val) :
      k.trueAt g u := by
    apply (normalize_correct g u k).mp
    intro s hs
    have bound (c) (hc : c ∈ s.classes) : nextAtom c ≤ marker o :=
      fresh_bound o.normalize [] c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨s,List.mem_flatMap.mpr ⟨k,hk,hs⟩,hc⟩))))
    exact (cone_law f w (marker o) tag s bound u).mpr ((normalize_correct f _ k).mpr yes s hs)
  have premise (k) (hk : k ∈ o.axioms) : holds k g root := by
    have yes := ok k hk
    cases k <;> first
      | exact preserve _ hk root yes
      | exact fun u _ => preserve _ hk u (yes u.val u.property)
  have result := h g root ((split_correct o rigid g root).2 marked premise)
  have old := cone_eval f w (marker o) tag
  have left := old o.lhs (fresh_bound o.normalize [] _ (by simp [Source.expressions,OWLSource.normalize]))
  have right := old o.rhs (fresh_bound o.normalize [] _ (by simp [Source.expressions,OWLSource.normalize]))
  cases scope with
  | here => exact fun x hx => (right root x).mp (result x ((left root x).mpr hx))
  | necessary =>
    intro u hu x hx
    let t : g.World := ⟨u,hu⟩
    exact (right t x).mp (result t hu x ((left t x).mpr hx))

theorem translation_correct (o : OWLSource v) (rigid : v.flexible = 0) (scope) {m}
    (d : DataMap (v.sig m)) :
    OWLEntails o scope d ↔ ¬∃ f : Frame _ d, (translate o scope).counter f :=
  (owl_entails_iff o rigid scope d).trans (reduction _ _ scope d)

private def cost (ss : List (Statement v)) := (ss.map Statement.nodes).sum + ss.length

private theorem split_cost (i : Nat) (ks : List (OWLAxiom v)) :
    cost (ks.flatMap fun k => (splitAxiom i k).1) +
      actualNodes (ks.filterMap fun k => (splitAxiom i k).2)
      ≤ cost (ks.flatMap OWLAxiom.normalize) + 8 * ks.length := by
  induction ks with
  | nil => simp [cost,actualNodes]
  | cons k ks ih =>
    simp only [cost,actualNodes,List.flatMap_cons,List.map_append,sumAppend,
      List.length_append,List.filterMap_cons,List.length_cons] at ih ⊢
    cases k
    case' classMember a _ | objectAssertion a _ _ | dataAssertion a _ _
        | negativeObjectAssertion a _ _ | negativeDataAssertion a _ _ => cases a
    all_goals simp [splitAxiom,OWLAxiom.normalize,classAssertion,forbidAssertion,
      Statement.nodes,Expr.nodes] at ih ⊢ <;> omega

theorem translation_bound (o : OWLSource v) (scope) :
    (translate o scope).nodes ≤ normalizedBudget o.nodes + 8 * o.axioms.length + 12 := by
  apply Nat.le_trans (reduce_nodes ..)
  have normal := normalize_size o
  have split := split_cost (marker o) o.axioms
  simp only [laws,assertions,Source.nodes,OWLSource.normalize,cost] at normal split ⊢
  omega

end ModalEL.Pointed
