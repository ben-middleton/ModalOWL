import ModalEL.Tree

namespace ModalEL

def Closed {s} (d : DataMap s) (o : Input s) (fs : List (Fact s)) :=
  ∀ k, Derivable d o fs k → k ∈ fs

def Representative {s d} (o : Input s) (fs : List (Fact s)) (t : Seed s) (p : Point s d) :=
  Test o fs t p ∧ ∀ q : Obs s, q.sees p → Implies d o fs t q

private noncomputable def namedAs {s d} (p : Local s d) (x : p.Obj) : Options s := by
  classical
  exact if h : ∃ a : Rig s, x = p.name (.inl a) then some h.choose else none

private theorem namedAs_ok {s d} (p : Local s d) (x) : tagOK p x (namedAs p x) := by
  classical
  unfold namedAs
  split
  · exact Exists.choose_spec ‹_›
  · trivial

theorem counter_of_closed {s d} {o : Input s} {fs : List (Fact s)}
    (closed : Closed d o fs) (clean : .clash ∉ fs)
    (materialize : ∀ t, (∃ p : Point s d, Test o fs t p) →
        ∃ p : Point s d, Representative o fs t p) :
    ∃ f : Frame s d, Counter o f := by
  classical
  let S := {t : Seed s // Fact.active t ∈ fs}
  let start : S := ⟨.root, closed _ trivial⟩
  have sat (t : S) : ∃ p : Point s d, Test o fs t.val p := by
    apply Classical.byContradiction
    intro h
    exact clean (closed _ (show Derivable d o fs .clash from ⟨t.val,t.property,h⟩))
  let pt (t : S) : Point s d := (materialize t.val (sat t)).choose
  have rep (t : S) : Representative o fs t.val (pt t) := (materialize t.val (sat t)).choose_spec
  have eqAt (u v : S) (a b : Rig s) (h : (pt u).loc.name (.inl a) = (pt u).loc.name (.inl b)) :
      (pt v).loc.name (.inl a) = (pt v).loc.name (.inl b) := by
    have ent := (rep u).2 (.equal a b) h
    exact (rep v).1.2.2.1 (.eqName a b) (closed _ ⟨u.val,u.property,ent⟩)
  let child (u : S) (i : Ix s) (x : (pt u).loc.Obj) (hx : (pt u).loc.proxy i x) : S :=
    ⟨.child i (namedAs (pt u).loc x), closed _ ⟨u.val,u.property,
      (rep u).2 (.existsGuard i _) ⟨x,hx,namedAs_ok _ _⟩⟩⟩
  -- An edge remembers the precise request that created its target.
  let E (u v : S) := (i : Ix s) × (x : (pt u).loc.Obj) ×'
    ∃ hx : (pt u).loc.proxy i x, v = child u i x hx
  have dataAt {u v : S} (e : E u v) :
      v.val = .child e.1 (namedAs (pt u).loc e.2.1) := by
    obtain ⟨_,h⟩ := e.2.2
    exact congrArg Subtype.val h
  have pass {u v : S} (e : E u v) (r : Row s) (h : r.sees (pt v)) :
      r.sees ⟨(pt u).loc,e.2.1⟩ := by
    let tag := namedAs (pt u).loc e.2.1
    have hv := dataAt e
    have ent := (rep v).2 (.row r) h
    rw [hv] at ent
    have active := v.property
    rw [hv] at active
    exact (rep u).1.2.2.1 (.transfer e.1 tag r) (closed _ ⟨active,ent⟩)
      e.2.1 ⟨e.2.2.choose,namedAs_ok _ _⟩
  have pointName {u v : S} (e : E u v) (a : Rig s) :
      (pt v).pt = (pt v).loc.name (.inl a) ↔ e.2.1 = (pt u).loc.name (.inl a) := by
    refine ⟨pass e (.pointEq a), ?_⟩
    intro ha
    have ex : ∃ b : Rig s, e.2.1 = (pt u).loc.name (.inl b) := ⟨a,ha⟩
    have hv := (rep v).1.2.2.2
    rw [dataAt e] at hv
    have ht := hv.2
    simp only [namedAs, dif_pos ex, tagOK] at ht
    exact ht.trans (eqAt u v _ a (ex.choose_spec.symm.trans ha))
  let R {u v : S} (e : E u v) (y : (pt v).loc.Obj) (x : (pt u).loc.Obj) :=
    (y = (pt v).pt ∧ x = e.2.1) ∨
      ∃ a : Rig s, y = (pt v).loc.name (.inl a) ∧ x = (pt u).loc.name (.inl a)
  have uniqueX {u v : S} (e : E u v) {y x z} (h : R e y x) (k : R e y z) : x = z := by
    rcases h with ⟨hy,hx⟩ | ⟨a,hy,hx⟩ <;> rcases k with ⟨ky,kz⟩ | ⟨b,ky,kz⟩
    · exact hx.trans kz.symm
    · exact hx.trans (((pointName e b).1 (hy.symm.trans ky)).trans kz.symm)
    · exact hx.trans (((pointName e a).1 (ky.symm.trans hy)).symm.trans kz.symm)
    · exact hx.trans ((eqAt v u a b (hy.symm.trans ky)).trans kz.symm)
  have uniqueY {u v : S} (e : E u v) {y z x} (h : R e y x) (k : R e z x) : y = z := by
    rcases h with ⟨hy,hx⟩ | ⟨a,hy,hx⟩ <;> rcases k with ⟨kz,kx⟩ | ⟨b,kz,kx⟩
    · exact hy.trans kz.symm
    · exact hy.trans (((pointName e b).2 (hx.symm.trans kx)).trans kz.symm)
    · exact hy.trans (((pointName e a).2 (kx.symm.trans hx)).symm.trans kz.symm)
    · exact hy.trans ((eqAt u v a b (hx.symm.trans kx)).trans kz.symm)
  let carry {u v : S} (e : E u v) (y : (pt v).loc.Obj) : Option (pt u).loc.Obj :=
    if h : ∃ x, R e y x then some h.choose else none
  have spec {u v : S} (e : E u v) (y x) : carry e y = some x ↔ R e y x := by
    dsimp [carry]
    split
    · rename_i h
      simp only [Option.some.injEq]
      exact ⟨fun eq => eq ▸ h.choose_spec, uniqueX e h.choose_spec⟩
    · rename_i h
      constructor
      · intro no; cases no
      · intro yes; exact False.elim (h ⟨x,yes⟩)
  let g : Diagram s d := {
    State := S, start := start, model := fun t => (pt t).loc, inhabited := fun t => ⟨(pt t).pt⟩, Edge := E, carry := carry
    carry_inj := fun {_ _} e {_ _ _} h k => uniqueY e ((spec e _ _).1 h) ((spec e _ _).1 k)
    carry_name := fun e a => (spec e _ _).2 (.inr ⟨a,rfl,rfl⟩)
    carry_proxy := by
      intro u v e y x h j hy
      rcases (spec e y x).1 h with ⟨rfl,rfl⟩ | ⟨a,rfl,rfl⟩
      · exact pass e (.pointProxy j) hy
      · exact pass e (.nameProxy j a) hy }
  refine ⟨g.frame,fun w => (rep w.1).1.1, g.proxy_exact o (fun u => (rep u).1.2.1) ?_,
    ⟨⟨start,.root⟩,(pt start).pt,(rep start).1.2.2.2⟩⟩
  intro u i x hx
  let v := child u i x hx
  let e : E u v := ⟨i,x,hx,rfl⟩
  exact ⟨v,e,(pt v).pt,(spec e _ _).2 (.inl ⟨rfl,rfl⟩),(rep v).1.2.2.2.1⟩

end ModalEL
