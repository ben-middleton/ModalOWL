import ModalEL.Tests

namespace ModalEL

/-- Only edge data are needed to construct a varying-domain S4 frame.
A partial injection from child to parent specifies the objects shared on an edge. -/
structure Diagram (s : Sig) (d : DataMap s) where
  State : Type
  start : State
  model : State → Local s d
  inhabited : ∀ u, Nonempty (model u).Obj
  Edge : State → State → Type
  carry : ∀ {u v}, Edge u v → (model v).Obj → Option (model u).Obj
  carry_inj : ∀ {u v} (e : Edge u v) {y z x}, carry e y = some x → carry e z = some x → y = z
  carry_name : ∀ {u v} (e : Edge u v) a,
    carry e ((model v).name (.inl a)) = some ((model u).name (.inl a))
  carry_proxy : ∀ {u v} (e : Edge u v) {y x}, carry e y = some x →
    ∀ j, (model v).proxy j y → (model u).proxy j x

namespace Diagram
variable {s : Sig} {d : DataMap s} {g : Diagram s d}

inductive Path (g : Diagram s d) : g.State → Type where
  | root : Path g g.start
  | next {u v} : Path g u → g.Edge u v → Path g v

def Path.depth {u} : Path g u → Nat
  | .root => 0
  | .next p _ => p.depth + 1

abbrev ID (g : Diagram s d) := Nat × ((u : g.State) × (g.model u).Obj)

/-- The birth depth and local occurrence identify an object. Two incomparable
branches may reuse an ID. No modal test relates incomparable worlds. -/
def Path.ident {u} : Path g u → (g.model u).Obj → g.ID
  | .root, x => (0, ⟨_, x⟩)
  | .next (v := v) p e, y => match g.carry e y with
    | some x => p.ident x
    | none => (p.depth + 1, ⟨v,y⟩)

theorem Path.bound {u} (p : Path g u) (x) : (p.ident x).1 ≤ p.depth := by
  induction p with
  | root => exact Nat.le_refl 0
  | next p e ih =>
    simp only [Path.ident, Path.depth]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

theorem Path.injects {u} (p : Path g u) {x y} (h : p.ident x = p.ident y) : x = y := by
  induction p with
  | root => simpa [Path.ident] using h
  | next p e ih =>
    cases hx : g.carry e x with
    | some a =>
      cases hy : g.carry e y with
      | some b =>
        have ab : a = b := ih (by simpa [Path.ident,hx,hy] using h)
        exact g.carry_inj e hx (hy.trans (congrArg some ab.symm))
      | none =>
        have he := congrArg Prod.fst h
        have hb := p.bound a
        simp [Path.ident,hx,hy] at he
        omega
    | none =>
      cases hy : g.carry e y with
      | none => simpa [Path.ident,hx,hy] using h
      | some b =>
        have he := congrArg Prod.fst h
        have hb := p.bound b
        simp [Path.ident,hx,hy] at he
        omega

theorem Path.rigid {u} (p : Path g u) (a) :
    p.ident ((g.model u).name (.inl a)) =
      (Path.root (g := g)).ident ((g.model g.start).name (.inl a)) := by
  induction p with
  | root => rfl
  | next p e ih => simpa [Path.ident,g.carry_name] using ih

abbrev World (g : Diagram s d) := (u : g.State) × Path g u

inductive Anc (g : Diagram s d) : g.World → g.World → Prop where
  | refl (w) : Anc g w w
  | next {w u v} {p : Path g u} (e : g.Edge u v) : Anc g w ⟨u,p⟩ → Anc g w ⟨v,.next p e⟩

theorem Anc.transitive {a b c} (h : Anc g a b) (h' : Anc g b c) : Anc g a c := by
  induction h' with
  | refl => exact h
  | next e _ ih => exact .next e ih

theorem Anc.le_depth {a b} (h : Anc g a b) : a.2.depth ≤ b.2.depth := by
  induction h with
  | refl => exact Nat.le_refl _
  | next e _ ih => exact Nat.le_succ_of_le ih

theorem Anc.propagates {w v} (h : Anc g w v) (x : (g.model w.1).Obj)
    (y : (g.model v.1).Obj) (same : w.2.ident x = v.2.ident y) (j)
    (hy : (g.model v.1).proxy j y) : (g.model w.1).proxy j x := by
  induction h with
  | refl =>
    exact (w.2.injects same) ▸ hy
  | next e h ih =>
    cases hc : g.carry e y with
    | some z =>
      exact ih z (by simpa [Path.ident,hc] using same) (g.carry_proxy e hc j hy)
    | none =>
      have he := congrArg Prod.fst same
      have hx := w.2.bound x
      have hl := h.le_depth
      dsimp only at hl
      simp [Path.ident,hc] at he
      omega

def frame (g : Diagram s d) : Frame s d where
  World := g.World
  nonempty := ⟨⟨g.start,.root⟩⟩
  Object := g.ID
  loc w := g.model w.1
  inhabited w := g.inhabited w.1
  place w := w.2.ident
  inj w := w.2.injects
  rigid w v a := (w.2.rigid a).trans (v.2.rigid a).symm
  acc := Anc g
  refl := .refl
  trans := Anc.transitive

theorem proxy_exact (g : Diagram s d) (o : Input s)
    (localRefl : ∀ u i x, (o.body i).holds (g.model u) x → (g.model u).proxy i x)
    (children : ∀ u i x, (g.model u).proxy i x → ∃ (v : g.State) (e : g.Edge u v) (y : (g.model v).Obj),
      g.carry e y = some x ∧ (o.body i).holds (g.model v) y)
    (w : g.World) (i) (x) :
    (g.frame.loc w).proxy i x ↔ g.frame.poss (fun v y => (o.body i).holds (g.frame.loc v) y) w x := by
  constructor
  · intro hx
    obtain ⟨v,e,y,hc,hy⟩ := children w.1 i x hx
    exact ⟨⟨v,.next w.2 e⟩, .next e (.refl w), y, by simp [frame,Path.ident,hc], hy⟩
  · rintro ⟨v,wv,y,eq,hy⟩
    exact Anc.propagates wv x y eq i (localRefl v.1 i y hy)

end Diagram
end ModalEL
