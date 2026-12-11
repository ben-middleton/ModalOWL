import ModalEL.Tests

namespace ModalEL
variable {s : Sig} {d : DataMap s}

def tagC : Options s → Concept s
  | none => .top | some a => .nom (.inl a)
def guardC (i : Ix s) (t : Options s) : Concept s := .conj (.proxy i) (tagC t)
def everywhereSome (c : Concept s) : Concept s := .someR .top c
def atName (b : Rig s) (c : Concept s) : Concept s := everywhereSome (.conj (.nom (.inl b)) c)

def Row.concept : Row s → Concept s
  | .pointProxy j => .proxy j
  | .pointEq b => .nom (.inl b)
  | .nameProxy j b => atName b (.proxy j)

def Obs.concept : Obs s → Concept s
  | .existsGuard i t => everywhereSome (guardC i t)
  | .equal a b => atName a (.nom (.inl b))
  | .row r => r.concept

@[simp] theorem tag_spec (l : Local s d) (t) (x) : (tagC t).holds l x ↔ tagOK l x t := by
  cases t <;> rfl

@[simp] theorem guard_spec (l : Local s d) (i t x) : (guardC i t).holds l x ↔ guardOK l i t x := by
  simp [guardC, guardOK, Concept.holds]

@[simp] theorem everywhere_spec (l : Local s d) (c x) :
    (everywhereSome c).holds l x ↔ ∃ y, c.holds l y := by
  simp [everywhereSome,Concept.holds,Local.rel]

@[simp] theorem atName_spec (l : Local s d) (b c x) :
    (atName b c).holds l x ↔ c.holds l (l.name (.inl b)) := by
  simp [atName,Concept.holds]

@[simp] theorem row_spec (p : Point s d) (r : Row s) : r.concept.holds p.loc p.pt ↔ r.sees p := by
  cases r <;> simp [Row.concept, Row.sees, Concept.holds]

@[simp] theorem obs_spec (p : Point s d) (q : Obs s) : q.concept.holds p.loc p.pt ↔ q.sees p := by
  cases q <;> simp [Obs.concept, Obs.sees, Concept.holds]

def Common.ax : Common s → Ax s
  | .eqName a b => .sub (.nom (.inl a)) (.nom (.inl b))
  | .transfer i t r => .sub (guardC i t) r.concept

@[simp] theorem common_spec (l : Local s d) (k : Common s) : k.ax.holds l ↔ k.valid l := by
  cases k with
  | eqName a b => simp [Common.ax,Ax.holds,Common.valid,Concept.holds]
  | transfer i t r =>
    simp only [Common.ax, Ax.holds, guard_spec, Common.valid]
    exact forall_congr' fun x => imp_congr_right fun _ => row_spec ⟨l,x⟩ r

structure Trial (s : Sig) where
  laws : List (Ax s)
  yes : List (Concept s)
  no : List (Concept s)

def Trial.admits (q : Trial s) (p : Point s d) :=
  (∀ a ∈ q.laws, a.holds p.loc) ∧ (∀ c ∈ q.yes, c.holds p.loc p.pt) ∧
    (∀ c ∈ q.no, ¬c.holds p.loc p.pt)

def Fact.toAx : Fact s → Option (Ax s)
  | .law k => some k.ax | _ => none

def asTrial (o : Input s) (fs : List (Fact s)) (t : Seed s) : Trial s :=
  let laws := o.axioms ++ (List.finRange s.proxies).map (fun i => Ax.sub (o.body i) (.proxy i))
    ++ fs.filterMap Fact.toAx
  match t with
  | .root => ⟨laws,[o.lhs],[o.rhs]⟩
  | .child i u => ⟨laws,[o.body i,tagC u],[]⟩

@[simp] theorem mem_indices {n} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩

theorem asTrial_spec (o : Input s) (fs : List (Fact s)) (t : Seed s) (p : Point s d) :
    (asTrial o fs t).admits p ↔ Test o fs t p := by
  have laws : (∀ a ∈ fs.filterMap Fact.toAx, a.holds p.loc) ↔
      ∀ k, Fact.law k ∈ fs → k.valid p.loc := by
    constructor
    · intro h k hk
      exact (common_spec _ _).mp (h _ (List.mem_filterMap.mpr ⟨_,hk,rfl⟩))
    · intro h a ha
      obtain ⟨f,hf,e⟩ := List.mem_filterMap.mp ha
      cases f with
      | law k => cases e; exact (common_spec _ _).mpr (h _ hf)
      | active => cases e
      | clash => cases e
  cases t <;> simp only [asTrial,Trial.admits,Test,Seed.ok,List.forall_mem_append,
    List.forall_mem_map, laws, mem_indices, true_implies, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, tag_spec, and_assoc]
  all_goals rfl

def Trial.deny (q : Trial s) (c : Concept s) : Trial s := { q with no := c :: q.no }

theorem deny_spec (q : Trial s) (c) (p : Point s d) :
    (q.deny c).admits p ↔ q.admits p ∧ ¬c.holds p.loc p.pt := by
  constructor
  · rintro ⟨laws,yes,no⟩
    exact ⟨⟨laws,yes,fun e he => no e (List.mem_cons_of_mem _ he)⟩,no _ (List.mem_cons_self ..)⟩
  · rintro ⟨⟨laws,yes,no⟩,hc⟩
    refine ⟨laws,yes,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc
    · exact no e he

/-- Ordinary OWL consistency needs a nonempty object domain. -/
def Consistent (d : DataMap s) (as : List (Ax s)) :=
  ∃ l : Local s d, Nonempty l.Obj ∧ ∀ a ∈ as, a.holds l

/-- Shift atomic class names to reserve class 0 for the marker. No individual
names are introduced; in particular the NAMED predicate used by keys is unchanged. -/
def Concept.shift : Concept s → Concept s
  | .atom i => .atom (i+1)
  | .conj a b => .conj a.shift b.shift
  | .someR r c => .someR r c.shift
  | c => c

def Ax.mapConcept (f : Concept s → Concept s) : Ax s → Ax s
  | .sub c e => .sub (f c) (f e)
  | .range r c => .range r (f c)
  | .key c rs ds => .key (f c) rs ds
  | a => a

def Local.unshift (l : Local s d) : Local s d := { l with atom := fun i => l.atom (i+1) }

@[simp] theorem unshift_rel (l : Local s d) : l.unshift.rel = l.rel := by
  funext r; cases r <;> rfl

@[simp] theorem unshift_dp (l : Local s d) : l.unshift.dataRel = l.dataRel := by
  funext r; cases r <;> rfl

@[simp] theorem shift_spec (l : Local s d) (c : Concept s) (x) :
    c.shift.holds l x ↔ c.holds l.unshift x := by
  induction c generalizing x <;> simp_all only [Concept.shift,Concept.holds,unshift_rel,unshift_dp] <;> rfl

theorem ax_shift (l : Local s d) (a : Ax s) :
    (a.mapConcept Concept.shift).holds l ↔ a.holds l.unshift := by
  cases a <;> simp only [Ax.mapConcept,Ax.holds,shift_spec,unshift_rel,unshift_dp] <;> rfl

def Trial.ordinary (q : Trial s) : List (Ax s) :=
  .sub .top (everywhereSome (.atom 0)) :: q.laws.map (Ax.mapConcept Concept.shift)
    ++ q.yes.map (fun c => .sub (.atom 0) c.shift)
    ++ q.no.map (fun c => .sub (.conj (.atom 0) c.shift) .bot)

theorem ordinary_spec (q : Trial s) : Consistent d q.ordinary ↔ ∃ p : Point s d, q.admits p := by
  constructor
  · rintro ⟨l,⟨x⟩,h⟩
    obtain ⟨p,hp⟩ := (everywhere_spec _ _ _).1 (h _ (List.mem_cons_self ..) x trivial)
    have base (a) (ha : a ∈ q.laws) := (ax_shift l a).1 (h _ (by
      simp only [Trial.ordinary,List.mem_append,List.mem_cons]
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)))))
    refine ⟨⟨l.unshift,p⟩,base,?_,?_⟩
    · intro c hc
      exact (shift_spec _ _ _).1 (h (.sub (.atom 0) c.shift) (by
        simp only [Trial.ordinary,List.mem_append]
        exact .inl (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩))) p hp)
    · intro c hc yes
      exact h (.sub (.conj (.atom 0) c.shift) .bot) (by
        simp only [Trial.ordinary,List.mem_append]
        exact .inr (List.mem_map.mpr ⟨c,hc,rfl⟩)) p
        ⟨hp,(shift_spec _ _ _).2 yes⟩
  · rintro ⟨⟨l,p⟩,h,yes,no⟩
    let v : Local s d := { l with atom := fun i x => match i with | 0 => x=p | n+1 => l.atom n x }
    have un : v.unshift = l := rfl
    refine ⟨v,⟨p⟩,?_⟩
    intro a ha
    simp only [Trial.ordinary,List.mem_cons,List.mem_append,List.mem_map] at ha
    rcases ha with ((rfl | ⟨b,hb,rfl⟩) | ⟨c,hc,rfl⟩) | ⟨c,hc,rfl⟩
    · exact fun x _ => (everywhere_spec _ _ _).2 ⟨p,rfl⟩
    · exact (ax_shift v b).2 (un ▸ h b hb)
    · intro x hx; change x=p at hx; subst x; exact (shift_spec _ _ _).2 (yes _ hc)
    · rintro x ⟨hx,hy⟩; change x=p at hx; subst x; exact no _ hc ((shift_spec v _ _).1 hy)

end ModalEL
