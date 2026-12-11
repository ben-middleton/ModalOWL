import ModalEL.RangeCondition

/-! Section 4. A range on an equivalent property can express A ⊑ ∀r.B
using a simple self role and a chain. The literal range test admits this
example, while the test with equivalences expanded rejects it. -/
namespace ModalEL.RangeExample

private abbrev r := Role.named 0
private abbrev h := Role.named 1
private abbrev q := Role.named 2
private abbrev aliasQ := Role.named 3

def encoding (s : Sig) : List (Ax s) :=
  [.sub (.atom 0) (.self h), .chain [h,r] q, .equivRoles [q,aliasQ], .range aliasQ (.atom 1)]

theorem literal_passes (s : Sig) : queryRangeOK (encoding s) := by
  intro pre last sup c _ chain imposed
  simp [encoding] at chain
  obtain ⟨_,rfl⟩ := chain
  cases imposed with
  | here hr => simp [encoding,q,aliasQ] at hr
  | via step _ => simp [encoding] at step

theorem expanded_fails (s : Sig) : ¬queryExpandedRangeOK (encoding s) := by
  intro ok
  have forced := ok [h] r q (.atom 1) (by decide) (.inl (by simp [encoding]))
    (Imposes.via (q := aliasQ) (.inr ⟨q,[q,aliasQ],rfl,by simp [encoding],by simp,by simp⟩)
      (.here (by simp [encoding])))
  cases forced with
  | here hr => simp [encoding,r,aliasQ] at hr
  | via step _ => simp [expandedChains,encoding,r,q,aliasQ] at step

/-- The original edge is role 0. Roles 1, 2 and 3 are fresh. -/
def extend {s d} (l : Local s d) (loop link twin : l.Obj → l.Obj → Prop) : Local s d :=
  {l with op := fun i => match i with
    | 1 => loop | 2 => link | 3 => twin | _ => l.op i}

theorem encoding_iff {s d} (l : Local s d) :
    (∃ loop link twin, ∀ a ∈ encoding s, a.holds (extend l loop link twin)) ↔
      (∀ x y, l.atom 0 x → l.op 0 x y → l.atom 1 y) := by
  constructor
  · rintro ⟨loop,link,twin,laws⟩ x y ax edge
    simp only [encoding,List.forall_mem_cons] at laws
    have selfEdge : loop x x := laws.1 x ax
    have pair : link x y := laws.2.1 x y ⟨x,selfEdge,y,edge,rfl⟩
    exact laws.2.2.2.1 x y (laws.2.2.1 q (by simp) aliasQ (by simp) x y pair)
  · intro universal
    let link := fun x y => l.atom 0 x ∧ l.op 0 x y
    refine ⟨fun x y => x = y ∧ l.atom 0 x,link,link,?_⟩
    simp only [encoding,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨fun x ax => ⟨rfl,ax⟩,?_,?_,fun x y edge => universal x y edge.1 edge.2⟩
    · rintro x y ⟨z,⟨rfl,ax⟩,w,edge,rfl⟩
      exact ⟨ax,edge⟩
    · intro a ha b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> exact fun _ _ edge => edge

end ModalEL.RangeExample
