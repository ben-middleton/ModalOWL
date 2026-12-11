import ModalEL.Logic

namespace ModalEL

structure Point (s : Sig) (d : DataMap s) where
  loc : Local s d
  pt : loc.Obj

abbrev Options (s : Sig) := Option (Rig s)

inductive Seed (s : Sig) where
  | root | child (i : Ix s) (t : Options s)
deriving DecidableEq

inductive Row (s : Sig) where
  | pointProxy (j : Ix s) | pointEq (b : Rig s) | nameProxy (j : Ix s) (b : Rig s)
deriving DecidableEq

inductive Common (s : Sig) where
  | eqName (a b : Rig s) | transfer (i : Ix s) (t : Options s) (r : Row s)
deriving DecidableEq

inductive Fact (s : Sig) where
  | active (t : Seed s) | law (k : Common s) | clash
deriving DecidableEq

def tagOK {s d} (l : Local s d) (x : l.Obj) : Options s → Prop
  | none => True
  | some a => x = l.name (.inl a)

def guardOK {s d} (l : Local s d) (i : Ix s) (t : Options s) (x : l.Obj) :=
  l.proxy i x ∧ tagOK l x t

def Row.sees {s d} (p : Point s d) : Row s → Prop
  | .pointProxy j => p.loc.proxy j p.pt
  | .pointEq b => p.pt = p.loc.name (.inl b)
  | .nameProxy j b => p.loc.proxy j (p.loc.name (.inl b))

def Common.valid {s d} (l : Local s d) : Common s → Prop
  | .eqName a b => l.name (.inl a) = l.name (.inl b)
  | .transfer i t r => ∀ x, guardOK l i t x → r.sees ⟨l,x⟩

def Seed.ok {s d} (o : Input s) (p : Point s d) : Seed s → Prop
  | .root => o.lhs.holds p.loc p.pt ∧ ¬o.rhs.holds p.loc p.pt
  | .child i t => (o.body i).holds p.loc p.pt ∧ tagOK p.loc p.pt t

def Test {s d} (o : Input s) (fs : List (Fact s)) (t : Seed s) (p : Point s d) :=
  (∀ a ∈ o.axioms, a.holds p.loc) ∧
  (∀ i x, (o.body i).holds p.loc x → p.loc.proxy i x) ∧
  (∀ k, Fact.law k ∈ fs → k.valid p.loc) ∧ t.ok o p

inductive Obs (s : Sig) where
  | existsGuard (i : Ix s) (t : Options s) | equal (a b : Rig s) | row (r : Row s)
deriving DecidableEq

def Obs.sees {s d} (p : Point s d) : Obs s → Prop
  | .existsGuard i t => ∃ x, guardOK p.loc i t x
  | .equal a b => p.loc.name (.inl a) = p.loc.name (.inl b)
  | .row r => r.sees p

def Implies {s} (d : DataMap s) (o : Input s) (fs : List (Fact s))
    (t : Seed s) (q : Obs s) := ∀ p : Point s d, Test o fs t p → q.sees p

/-- One candidate addition to the saturation table, with inconsistency represented
by a distinguished fact. A scan may safely keep deriving facts after a clash. -/
def Derivable {s} (d : DataMap s) (o : Input s) (fs : List (Fact s)) : Fact s → Prop
  | .active .root => True
  | .active (.child i t) => ∃ u, .active u ∈ fs ∧ Implies d o fs u (.existsGuard i t)
  | .law (.eqName a b) => ∃ u, .active u ∈ fs ∧ Implies d o fs u (.equal a b)
  | .law (.transfer i t r) => .active (.child i t) ∈ fs ∧ Implies d o fs (.child i t) (.row r)
  | .clash => ∃ u, .active u ∈ fs ∧ ¬∃ p : Point s d, Test o fs u p

def Invariant {s d} (o : Input s) (f : Frame s d) (fs : List (Fact s)) :=
  (∀ t, Fact.active t ∈ fs → ∃ w x, t.ok o ⟨f.loc w, x⟩) ∧
  (∀ k, Fact.law k ∈ fs → ∀ w, k.valid (f.loc w)) ∧ Fact.clash ∉ fs

theorem invariant_nil {s d} (o : Input s) (f : Frame s d) : Invariant o f [] := by
  simp [Invariant]

theorem invariant_add {s d} {o : Input s} {f : Frame s d} (hc : Counter o f)
    {fs} (inv : Invariant o f fs) {new : Fact s} (hn : Derivable d o fs new) :
    Invariant o f (new :: fs) := by
  obtain ⟨laws, proxy, root⟩ := hc
  obtain ⟨active, common, clean⟩ := inv
  have testAt (w) (x : (f.loc w).Obj) (t) (h : t.ok o ⟨f.loc w, x⟩) :
      Test o fs t ⟨f.loc w, x⟩ :=
    ⟨laws w, fun i y hy => (proxy w i y).2 ⟨w,f.refl w,y,rfl,hy⟩,
      fun k hk => common k hk w, h⟩
  have witness (w) (i) (t) (x) (hg : guardOK (f.loc w) i t x) :
      ∃ v, f.acc w v ∧ ∃ y, f.place w x = f.place v y ∧
        (Seed.child i t).ok o ⟨f.loc v,y⟩ := by
    obtain ⟨v, acc, y, same, body⟩ := (proxy w i x).1 hg.1
    refine ⟨v, acc, y, same, body, ?_⟩
    cases t with
    | none => trivial
    | some a => exact f.inj v (same.symm.trans ((congrArg (f.place w) hg.2).trans (f.rigid w v a)))
  have back (w v) (j) (x y) (acc : f.acc w v) (same : f.place w x = f.place v y)
      (hy : (f.loc v).proxy j y) : (f.loc w).proxy j x := by
    obtain ⟨u, vu, z, yz, hz⟩ := (proxy v j y).1 hy
    exact (proxy w j x).2 ⟨u, f.trans acc vu, z, same.trans yz, hz⟩
  have add : (match new with
    | .active t => ∃ w x, t.ok o ⟨f.loc w, x⟩
    | .law k => ∀ w, k.valid (f.loc w)
    | .clash => False) := by
    cases new with
    | active t =>
      cases t with
      | root => exact root
      | child i t =>
        obtain ⟨u, hu, ent⟩ := hn
        obtain ⟨w,x,hx⟩ := active u hu
        obtain ⟨z,hz⟩ := ent _ (testAt w x u hx)
        obtain ⟨v,_,y,_,hy⟩ := witness w i t z hz
        exact ⟨v,y,hy⟩
    | law k =>
      cases k with
      | eqName a b =>
        obtain ⟨u, hu, ent⟩ := hn
        obtain ⟨v,x,hx⟩ := active u hu
        have eq := ent _ (testAt v x u hx)
        intro w
        exact f.inj w ((f.rigid w v a).trans ((congrArg (f.place v) eq).trans (f.rigid v w b)))
      | transfer i t r =>
        intro w x hx
        obtain ⟨v,wv,y,xy,hy⟩ := witness w i t x hx
        have obs := hn.2 _ (testAt v y _ hy)
        cases r with
        | pointProxy j => exact back w v j x y wv xy obs
        | pointEq b => exact f.inj w (xy.trans ((congrArg (f.place v) obs).trans (f.rigid v w b)))
        | nameProxy j b => exact back w v j _ _ wv (f.rigid w v b) obs
    | clash =>
      obtain ⟨u,hu,empty⟩ := hn
      obtain ⟨w,x,hx⟩ := active u hu
      exact empty ⟨_,testAt w x u hx⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with h | h
    · subst new; exact add
    · exact active t h
  · intro k hk
    rcases List.mem_cons.mp hk with h | h
    · subst new; exact add
    · exact common k h
  · intro h
    rcases List.mem_cons.mp h with h | h
    · subst new; exact add
    · exact clean h

end ModalEL
