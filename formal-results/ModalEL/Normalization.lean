import ModalEL.Verification

/-! World-local normalization of OWL 2 EL. Class membership and inclusion
    from a singleton agree within a single world. PointedOWL separates
    class and property assertions before normalizing the necessary part of an ontology.
    Pairwise normalization uses occurrence positions, including repeats. -/
namespace ModalEL
variable {v : Vocabulary}

abbrev Individual (v : Vocabulary) := Name (v.sig 0)
abbrev Literal (v : Vocabulary) := Lit (v.sig 0)

def hasObjectValue (r : Role) (a : Individual v) : Expr v := .someR r (.nom a)
def hasDataValue (r : DRole) (i : Literal v) : Expr v := .dataSome r (.one i)

theorem hasObjectValue_eval {m d} (f : Frame (v.sig m) d) (w x r a) :
    (hasObjectValue r a).eval f w x ↔ (f.loc w).rel r x ((f.loc w).name a) := by
  simp [hasObjectValue,Expr.eval]

theorem hasDataValue_eval {m d} (f : Frame (v.sig m) d) (w x r i) :
    (hasDataValue r i).eval f w x ↔ (f.loc w).dataRel r x (d.lit i) := by
  simp [hasDataValue,Expr.eval,liftRange,DR.holds]

def classAssertion (a : Individual v) (c : Expr v) : Statement v := .sub (.nom a) c
def forbidAssertion (a : Individual v) (c : Expr v) : Statement v := .sub (.conj (.nom a) c) .bot

private theorem class_assert {m d} (f : Frame (v.sig m) d) (w a c) :
    (classAssertion a c).trueAt f w ↔ c.eval f w ((f.loc w).name a) := by
  simp [classAssertion,Statement.trueAt,Expr.eval]

private theorem forbid_assert {m d} (f : Frame (v.sig m) d) (w a c) :
    (forbidAssertion a c).trueAt f w ↔ ¬c.eval f w ((f.loc w).name a) := by
  simp [forbidAssertion,Statement.trueAt,Expr.eval]

/-- All ordered-by-position pairs with the first position strictly earlier. -/
def positionPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ positionPairs xs

theorem positionPairs_spec {α : Type} (rel : α → α → Prop) (xs : List α) :
    (∀ p ∈ positionPairs xs, rel p.1 p.2) ↔ xs.Pairwise rel := by
  induction xs with
  | nil => simp [positionPairs]
  | cons x xs ih => simp only [positionPairs,List.forall_mem_append,List.forall_mem_map,List.pairwise_cons,ih]

inductive OWLAxiom (v : Vocabulary) where
  | core (a : Statement v)
  | equivalentClasses (cs : List (Expr v)) | disjointClasses (cs : List (Expr v))
  | objectDomain (r : Role) (c : Expr v) | dataDomain (r : DRole) (c : Expr v)
  | subObjectProperty (r q : Role) | reflexive (r : Role) | transitive (r : Role)
  | equivalentDataProperties (rs : List DRole)
  | classMember (a : Individual v) (c : Expr v)
  | objectAssertion (a : Individual v) (r : Role) (b : Individual v)
  | negativeObjectAssertion (a : Individual v) (r : Role) (b : Individual v)
  | dataAssertion (a : Individual v) (r : DRole) (i : Literal v)
  | negativeDataAssertion (a : Individual v) (r : DRole) (i : Literal v)
  | sameIndividuals (as : List (Individual v)) | differentIndividuals (as : List (Individual v))
  | subTopData | annotationOrDeclaration

def OWLAxiom.normalize : OWLAxiom v → List (Statement v)
  | .core a => [a]
  | .equivalentClasses cs => (positionPairs cs).flatMap fun (a,b) => [.sub a b,.sub b a]
  | .disjointClasses cs => (positionPairs cs).map fun (a,b) => .sub (.conj a b) .bot
  | .objectDomain r c => [.sub (.someR r .top) c]
  | .dataDomain r c => [.sub (.dataSome r (.base .all)) c]
  | .subObjectProperty r q => [.chain [r] q]
  | .reflexive r => [.chain [] r] | .transitive r => [.chain [r,r] r]
  | .equivalentDataProperties rs => (positionPairs rs).flatMap fun (a,b) => [.dsub a b,.dsub b a]
  | .classMember a c => [classAssertion a c]
  | .objectAssertion a r b => [classAssertion a (hasObjectValue r b)]
  | .negativeObjectAssertion a r b => [forbidAssertion a (hasObjectValue r b)]
  | .dataAssertion a r i => [classAssertion a (hasDataValue r i)]
  | .negativeDataAssertion a r i => [forbidAssertion a (hasDataValue r i)]
  | .sameIndividuals as => (positionPairs as).map fun (a,b) => classAssertion a (.nom b)
  | .differentIndividuals as => (positionPairs as).map fun (a,b) => forbidAssertion a (.nom b)
  | .subTopData | .annotationOrDeclaration => []

def OWLAxiom.trueAt {m d} (f : Frame (v.sig m) d) (w : f.World) : OWLAxiom v → Prop
  | .core a => a.trueAt f w
  | .equivalentClasses cs => cs.Pairwise fun a b => ∀ x, a.eval f w x ↔ b.eval f w x
  | .disjointClasses cs => cs.Pairwise fun a b => ∀ x, ¬(a.eval f w x ∧ b.eval f w x)
  | .objectDomain r c => ∀ x y, (f.loc w).rel r x y → c.eval f w x
  | .dataDomain r c => ∀ x val, (f.loc w).dataRel r x val → c.eval f w x
  | .subObjectProperty r q => ∀ x y, (f.loc w).rel r x y → (f.loc w).rel q x y
  | .reflexive r => ∀ x, (f.loc w).rel r x x
  | .transitive r => ∀ x y z, (f.loc w).rel r x y → (f.loc w).rel r y z → (f.loc w).rel r x z
  | .equivalentDataProperties rs => rs.Pairwise fun a b => ∀ x z,
        (f.loc w).dataRel a x z ↔ (f.loc w).dataRel b x z
  | .classMember a c => c.eval f w ((f.loc w).name a)
  | .objectAssertion a r b => (f.loc w).rel r ((f.loc w).name a) ((f.loc w).name b)
  | .negativeObjectAssertion a r b => ¬(f.loc w).rel r ((f.loc w).name a) ((f.loc w).name b)
  | .dataAssertion a r i => (f.loc w).dataRel r ((f.loc w).name a) (d.lit i)
  | .negativeDataAssertion a r i => ¬(f.loc w).dataRel r ((f.loc w).name a) (d.lit i)
  | .sameIndividuals as => as.Pairwise fun a b => (f.loc w).name a = (f.loc w).name b
  | .differentIndividuals as => as.Pairwise fun a b => (f.loc w).name a ≠ (f.loc w).name b
  | .subTopData | .annotationOrDeclaration => True

theorem normalize_correct {m d} (f : Frame (v.sig m) d) (w) (a : OWLAxiom v) :
    (∀ k ∈ a.normalize, k.trueAt f w) ↔ a.trueAt f w := by
  cases a <;>
    simp only [OWLAxiom.normalize,OWLAxiom.trueAt,←positionPairs_spec,List.forall_mem_map,
      List.forall_mem_flatMap,List.forall_mem_cons,List.not_mem_nil,
      implies_true,and_true,class_assert,forbid_assert,hasObjectValue_eval,hasDataValue_eval]
  all_goals simp [Statement.trueAt,Ax.holds,Expr.eval,walk,DR.holds,liftRange,Tag.inRange]

  case sameIndividuals => rfl
  case differentIndividuals => rfl
  case transitive => exact ⟨fun h x y z => h x z y,fun h x z y => h x y z⟩
  case equivalentClasses =>
    exact ⟨fun h a b hab x => ⟨(h a b hab).1 x,(h a b hab).2 x⟩,
      fun h a b hab => ⟨fun x => (h a b hab x).1,fun x => (h a b hab x).2⟩⟩
  case equivalentDataProperties =>
    exact ⟨fun h a b hab x z => ⟨(h a b hab).1 x z,(h a b hab).2 x z⟩,
      fun h a b hab => ⟨fun x z => (h a b hab x z).1,fun x z => (h a b hab x z).2⟩⟩

structure OWLSource (v : Vocabulary) where
  axioms : List (OWLAxiom v)
  lhs : Expr v
  rhs : Expr v

def OWLSource.normalize (o : OWLSource v) : Source v := ⟨o.axioms.flatMap OWLAxiom.normalize,o.lhs,o.rhs⟩
/-- Countermodel for the auxiliary problem with laws at every world. -/
def OWLSource.counter {m d} (o : OWLSource v) (f : Frame (v.sig m) d) :=
  (∀ w a, a ∈ o.axioms → a.trueAt f w) ∧ ∃ w x, o.lhs.eval f w x ∧ ¬o.rhs.eval f w x

theorem OWLSource.counter_normalize {m d} (o : OWLSource v) (f : Frame (v.sig m) d) :
    o.normalize.counter f ↔ o.counter f := by
  apply and_congr_left'
  constructor
  · intro h w a ha
    exact (normalize_correct f w a).1 (fun k hk => h w k (List.mem_flatMap.mpr ⟨a,ha,hk⟩))
  · intro h w k hk
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
    exact (normalize_correct f w a).2 (h w a ha) k hk

theorem verifyOWL (o : OWLSource v) (d : DataMap (Slots o.normalize.table)) {oracle}
    (ok : CorrectOnQueries d o.normalize.compile oracle) :
    (o.normalize.decideSubsumption oracle).1 = true ↔ ¬∃ f : Frame _ d, o.counter f := by
  simpa only [OWLSource.counter_normalize] using verification o.normalize d ok

end ModalEL
