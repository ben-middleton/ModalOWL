import ModalEL.Algorithm

namespace ModalEL

/-- Surface concepts have no proxy indices. The compiler sizes the proxy
alphabet from the actual input, including both sides of the query. -/
structure Vocabulary where
  rigid : Nat
  flexible : Nat
  literals : Nat

def Vocabulary.sig (a : Vocabulary) (m : Nat) : Sig := ⟨a.rigid,a.flexible,a.literals,m⟩

variable {a : Vocabulary}

def liftRange {m : Nat} : DR (a.sig 0) → DR (a.sig m)
  | .base t => .base t | .one i => .one i | .inter r t => .inter (liftRange r) (liftRange t)

inductive Expr (a : Vocabulary) where
  | top | bot | atom (k : Nat) | nom (b : Name (a.sig 0))
  | conj (c e : Expr a) | someR (r : Role) (c : Expr a) | self (r : Role)
  | dataSome (r : DRole) (t : DR (a.sig 0)) | diamond (c : Expr a)
deriving DecidableEq

def Expr.fillers : Expr a → List (Expr a)
  | .conj c e => c.fillers ++ e.fillers
  | .someR _ c => c.fillers
  | .diamond c => c :: c.fillers
  | _ => []

theorem Expr.nested (c : Expr a) {b q} (hb : b ∈ c.fillers) (hq : q ∈ b.fillers) :
    q ∈ c.fillers := by
  induction c with
  | conj c e ih jh =>
    rcases List.mem_append.mp hb with h | h
    · exact List.mem_append_left _ (ih h)
    · exact List.mem_append_right _ (jh h)
  | someR _ _ ih => exact ih hb
  | diamond c ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact List.mem_cons_of_mem _ hq
    · exact List.mem_cons_of_mem _ (ih h)
  | _ => contradiction

/-- Ordinary constructors are interpreted locally. The modal constructor uses
cross-world identity and reachability directly, without consulting any proxy. -/
def Expr.eval {m d} (f : Frame (a.sig m) d) : Expr a → (w : f.World) → (f.loc w).Obj → Prop
  | .top, _, _ => True | .bot, _, _ => False
  | .atom k, w, x => (f.loc w).atom k x | .nom b, w, x => x = (f.loc w).name b
  | .conj c e, w, x => c.eval f w x ∧ e.eval f w x
  | .someR r c, w, x => ∃ y, (f.loc w).rel r x y ∧ c.eval f w y
  | .self r, w, x => (f.loc w).rel r x x
  | .dataSome r t, w, x => ∃ v, (f.loc w).dataRel r x v ∧ (liftRange t).holds d v
  | .diamond c, w, x => f.poss (fun v y => c.eval f v y) w x

abbrev Slots (tab : List (Expr a)) := a.sig tab.length

def slot (tab : List (Expr a)) (c : Expr a) : Option (Ix (Slots tab)) :=
  if h : c ∈ tab then some ⟨tab.idxOf c,List.idxOf_lt_length h⟩ else none

private theorem get_idx {α : Type} [DecidableEq α] {c : α} {xs : List α} (h : c ∈ xs) :
    xs[xs.idxOf c]'(List.idxOf_lt_length h) = c := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = c
    · subst x; simp
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,eq] using ih mem

def Expr.flat (tab : List (Expr a)) : Expr a → Concept (Slots tab)
  | .top => .top | .bot => .bot | .atom k => .atom k | .nom b => .nom b
  | .conj c e => .conj (c.flat tab) (e.flat tab)
  | .someR r c => .someR r (c.flat tab)
  | .self r => .self r | .dataSome r t => .dataSome r (liftRange t)
  | .diamond c => match slot tab c with | some i => .proxy i | none => .bot

def definitionAt (tab : List (Expr a)) (i : Ix (Slots tab)) := tab[i.val]'i.isLt

theorem slot_spec {tab : List (Expr a)} {c} (hc : c ∈ tab) :
    ∃ i, slot tab c = some i ∧ definitionAt tab i = c := by
  exact ⟨_,dif_pos hc,get_idx hc⟩

inductive Statement (a : Vocabulary) where
  | sub (c e : Expr a) | chain (rs : List Role) (r : Role) | range (r : Role) (c : Expr a)
  | equivRoles (rs : List Role)
  | dsub (r q : DRole) | drange (r : DRole) (t : DR (a.sig 0)) | functional (r : DRole)
  | key (c : Expr a) (rs : List Role) (ds : List DRole)

def Statement.classes : Statement a → List (Expr a)
  | .sub c e => [c,e] | .range _ c | .key c _ _ => [c] | _ => []

def Statement.lower (tab : List (Expr a)) : Statement a → Ax (Slots tab)
  | .sub c e => .sub (c.flat tab) (e.flat tab) | .chain rs r => .chain rs r
  | .equivRoles rs => .equivRoles rs
  | .range r c => .range r (c.flat tab) | .dsub r q => .dsub r q
  | .drange r t => .drange r (liftRange t) | .functional r => .functional r
  | .key c rs ds => .key (c.flat tab) rs ds

def Statement.trueAt {m d} (f : Frame (a.sig m) d) (w : f.World) : Statement a → Prop
  | .sub c e => ∀ x, c.eval f w x → e.eval f w x
  | .range r c => ∀ x y, (f.loc w).rel r x y → c.eval f w y
  | .key c rs ds => ∀ x y, c.eval f w x → c.eval f w y → (f.loc w).named x → (f.loc w).named y →
      (∀ r ∈ rs, ∃ z, (f.loc w).named z ∧ (f.loc w).rel r x z ∧ (f.loc w).rel r y z) →
      (∀ r ∈ ds, ∃ v, (f.loc w).dataRel r x v ∧ (f.loc w).dataRel r y v) → x = y
  | .equivRoles rs => (Ax.equivRoles rs).holds (f.loc w)
  | .chain rs r => (Ax.chain rs r).holds (f.loc w)
  | .dsub r q => (Ax.dsub r q).holds (f.loc w)
  | .drange r t => (Ax.drange r (liftRange t)).holds (f.loc w)
  | .functional r => (Ax.functional r).holds (f.loc w)

structure Source (a : Vocabulary) where
  axioms : List (Statement a)
  lhs : Expr a
  rhs : Expr a

def Source.expressions (o : Source a) := o.lhs :: o.rhs :: o.axioms.flatMap Statement.classes
/-- One slot per occurrence for the bounds. The first slot for a filler is
used by every equal occurrence during flattening, including in role ranges. -/
def Source.table (o : Source a) := o.expressions.flatMap Expr.fillers
def Source.compile (o : Source a) : Input (Slots o.table) :=
  ⟨o.axioms.map (Statement.lower o.table),fun i => (definitionAt o.table i).flat o.table,
    o.lhs.flat o.table,o.rhs.flat o.table⟩

def Source.counter {m d} (o : Source a) (f : Frame (a.sig m) d) :=
  (∀ w k, k ∈ o.axioms → k.trueAt f w) ∧ ∃ w x, o.lhs.eval f w x ∧ ¬o.rhs.eval f w x

private theorem flatten_truth (tab : List (Expr a)) {d} (f : Frame (Slots tab) d)
    (law : ∀ i w x, (f.loc w).proxy i x ↔
      f.poss (fun v y => ((definitionAt tab i).flat tab).holds (f.loc v) y) w x)
    (c : Expr a) (inc : ∀ b ∈ c.fillers, b ∈ tab) (w x) :
    (c.flat tab).holds (f.loc w) x ↔ c.eval f w x := by
  induction c generalizing w x with
  | conj c e ih jh =>
    simp only [Expr.fillers,List.forall_mem_append] at inc
    exact and_congr (ih inc.1 _ _) (jh inc.2 _ _)
  | someR _ _ ih => simp [Expr.flat,Concept.holds,Expr.eval,ih inc]
  | diamond c ih =>
    have ⟨i,hi,ec⟩ := slot_spec (inc _ (List.mem_cons_self ..))
    have sub (b) (h : b ∈ c.fillers) := inc b (List.mem_cons_of_mem _ h)
    simp [Expr.flat,hi,Concept.holds,Expr.eval,law,Frame.poss,ec,ih sub]
  | _ => rfl

def Frame.setProxy {s d} (f : Frame s d) (p : (w : f.World) → Ix s → (f.loc w).Obj → Prop) :
    Frame s d := { f with loc := fun w => {f.loc w with proxy := p w} }

private theorem replaceRel {s d} (l : Local s d) (p) : ({l with proxy := p} : Local s d).rel = l.rel := by
  funext r; cases r <;> rfl
private theorem replaceData {s d} (l : Local s d) (p) : ({l with proxy := p} : Local s d).dataRel = l.dataRel := by
  funext r; cases r <;> rfl

private def expanded (tab : List (Expr a)) {d} (f : Frame (Slots tab) d) :=
  f.setProxy (fun w i => f.poss (fun v y => (definitionAt tab i).eval f v y) w)

private theorem expand_truth (tab : List (Expr a)) {d} (f : Frame (Slots tab) d)
    (c : Expr a) (inc : ∀ b ∈ c.fillers, b ∈ tab) (w x) :
    (c.flat tab).holds ((expanded tab f).loc w) x ↔ c.eval f w x := by
  induction c generalizing w x with
  | conj c e ih jh =>
    simp only [Expr.fillers,List.forall_mem_append] at inc
    exact and_congr (ih inc.1 _ _) (jh inc.2 _ _)
  | someR _ _ ih =>
    simp only [Expr.flat,Concept.holds,Expr.eval,ih inc]
    rw [show ((expanded tab f).loc w).rel = (f.loc w).rel from replaceRel ..]
    rfl
  | self | dataSome => simp [Expr.flat,Concept.holds,Expr.eval,expanded,Frame.setProxy,replaceRel,replaceData]
  | diamond c _ =>
    obtain ⟨i,hi,ec⟩ := slot_spec (inc _ (List.mem_cons_self ..))
    simp [Expr.flat,hi,Concept.holds,expanded,Frame.setProxy,ec,Expr.eval]
  | _ => rfl

/-- Change the class interpretation in each axiom position while retaining
the local role, data, name and key interpretations. -/
private theorem ax_truth (tab : List (Expr a)) {d} (f : Frame (Slots tab) d)
    (w) (p : Ix (Slots tab) → (f.loc w).Obj → Prop) (k : Statement a)
    (h : ∀ c ∈ k.classes, ∀ x, (c.flat tab).holds {f.loc w with proxy := p} x ↔ c.eval f w x) :
    (k.lower tab).holds {f.loc w with proxy := p} ↔ k.trueAt f w := by
  cases k <;> simp only [Statement.classes,List.forall_mem_cons] at h <;>
    simp_all [Statement.lower,Statement.trueAt,Ax.holds,replaceRel,replaceData]

theorem Source.counter_equiv (o : Source a) (d : DataMap (Slots o.table)) :
    (∃ f : Frame _ d, Counter o.compile f) ↔ ∃ f : Frame _ d, o.counter f := by
  have scope (c) (hc : c ∈ o.expressions) (b) (hb : b ∈ c.fillers) : b ∈ o.table :=
    List.mem_flatMap.mpr ⟨c,hc,hb⟩
  have cl (k) (hk : k ∈ o.axioms) (c) (hc : c ∈ k.classes) : c ∈ o.expressions :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k,hk,hc⟩))
  have left := scope o.lhs (List.mem_cons_self ..)
  have right := scope o.rhs (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  constructor
  · rintro ⟨f,h,proxy,w,x,yes,no⟩
    have truth := flatten_truth o.table f (fun i v y => proxy v i y)
    refine ⟨f,?_,w,x,(truth _ left w x).1 yes,fun bad => no ((truth _ right w x).2 bad)⟩
    intro v k hk
    exact (ax_truth o.table f v (f.loc v).proxy k (fun c hc => truth c (scope c (cl k hk c hc)) v)).1
      (h v _ (List.mem_map.mpr ⟨k,hk,rfl⟩))
  · rintro ⟨f,h,w,x,yes,no⟩
    let g := expanded o.table f
    have truth := expand_truth o.table f
    refine ⟨g,?_,?_,w,x,(truth _ left w x).2 yes,fun bad => no ((truth _ right w x).1 bad)⟩
    · intro v k hk
      change k ∈ o.axioms.map (Statement.lower o.table) at hk
      obtain ⟨k0,h0,rfl⟩ := List.mem_map.mp hk
      exact (ax_truth o.table f v (g.loc v).proxy k0
        (fun c hc => truth c (scope c (cl k0 h0 c hc)) v)).2 (h v k0 h0)
    · intro v i y
      have mem : definitionAt o.table i ∈ o.table := List.getElem_mem _
      obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp mem
      have sub (b) (hb : b ∈ (definitionAt o.table i).fillers) := scope c hc b (c.nested hi hb)
      change (∃ u, f.acc v u ∧ ∃ z, f.place v y = f.place u z ∧ (definitionAt o.table i).eval f u z) ↔
        ∃ u, f.acc v u ∧ ∃ z, f.place v y = f.place u z ∧
          ((definitionAt o.table i).flat o.table).holds ((expanded o.table f).loc u) z
      simp only [truth _ sub]

def Source.decideSubsumption (o : Source a) (oracle : List (Ax (Slots o.table)) → Bool) :=
  classifyPair o.compile oracle

theorem Source.decideSubsumption_correct (o : Source a) (d : DataMap (Slots o.table)) {oracle}
    (ok : OrdinaryCorrect d oracle) :
    (o.decideSubsumption oracle).1 = true ↔ ¬∃ f : Frame _ d, o.counter f :=
  (classifyPair_correct o.compile d ok).trans (not_congr (o.counter_equiv d))

end ModalEL
