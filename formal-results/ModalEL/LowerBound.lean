import ModalEL.Verification

namespace ModalEL
variable {s : Sig}

def ordinaryCounter (o : Input s) (d : DataMap s) := ∃ p : Point s d,
  (∀ a ∈ o.axioms, a.holds p.loc) ∧ o.lhs.holds p.loc p.pt ∧ ¬o.rhs.holds p.loc p.pt

/-- Add two reserved class IDs, renaming old atoms up by two. Only the two
directions of inclusion needed to preserve a counterexample are necessary. -/
def atomize (o : Input s) : Input s := {
  o with lhs := .atom 0, rhs := .atom 1
         axioms := .sub (.atom 0) o.lhs.shift.shift :: .sub o.rhs.shift.shift (.atom 1) ::
           (o.axioms.map (Ax.mapConcept Concept.shift)).map (Ax.mapConcept Concept.shift) }

theorem atomize_correct (o : Input s) (d : DataMap s) :
    ordinaryCounter (atomize o) d ↔ ordinaryCounter o d := by
  constructor
  · rintro ⟨⟨l,p⟩,laws,yes,no⟩
    refine ⟨⟨l.unshift.unshift,p⟩,?_,?_,?_⟩
    · intro a ha
      apply (ax_shift _ _).mp
      apply (ax_shift _ _).mp
      exact laws _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,ha,rfl⟩,rfl⟩)))
    · exact (shift_spec ..).1 ((shift_spec ..).1
        (laws _ (List.mem_cons_self ..) p yes))
    · intro bad
      exact no (laws _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) p
        ((shift_spec ..).2 ((shift_spec ..).2 bad)))
  · rintro ⟨⟨l,p⟩,laws,yes,no⟩
    let v : Local s d := {l with atom := fun i =>
      match i with | 0 => o.lhs.holds l | 1 => o.rhs.holds l | k+2 => l.atom k}
    have un : v.unshift.unshift = l := rfl
    refine ⟨⟨v,p⟩,?_,yes,no⟩
    intro a ha
    change a ∈ _ :: _ :: List.map _ (List.map _ o.axioms) at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fun x h => (shift_spec ..).2 ((shift_spec ..).2 h)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fun x h => (shift_spec ..).1 ((shift_spec ..).1 h)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨a,haOrig,rfl⟩ := List.mem_map.mp hb
    exact (ax_shift ..).2 ((ax_shift ..).2 (un ▸ laws a haOrig))

theorem atomic_lower_reduction (o : Input s) (d : DataMap s) (empty : s.proxies = 0) :
    (∃ f : Frame s d, Counter (atomize o) f) ↔ ordinaryCounter o d :=
  (modalFree_conservative _ _ empty).trans (atomize_correct ..)

end ModalEL
