import ModalEL.SurfaceBounds
import ModalEL.RangeCondition

/-! Pointed S4 consequence. Keep necessary laws in the ordinary source and
    supply the actual class assertions separately. Only the query changes. -/
namespace ModalEL.Pointed
variable {v : Vocabulary}

structure Assertion (v : Vocabulary) where
  subject : Fin v.rigid
  type : Expr v

def Actual (A : List (Assertion v)) {m d} (f : Frame (v.sig m) d) (w : f.World) :=
  ∀ a ∈ A, a.type.eval f w ((f.loc w).name (.inl a.subject))

def Models (laws : List (Statement v)) (A : List (Assertion v)) {m d} (f : Frame (v.sig m) d)
    (w : f.World) :=
  (∀ u, f.acc w u → ∀ k ∈ laws, k.trueAt f u) ∧ Actual A f w

/-- The point test is internal, for consistency, actual membership and
    nonemptiness at the evaluation world. SubClassOf always uses `necessary`. -/
inductive Scope where
  | here | necessary

def Scope.atWorld {s d} (f : Frame s d) (w : f.World) (p : f.World → Prop) : Scope → Prop
  | .here => p w
  | .necessary => ∀ u, f.acc w u → p u

def Entails (o : Source v) (A : List (Assertion v)) (scope : Scope) {m}
    (d : DataMap (v.sig m)) :=
  ∀ (f : Frame _ d) (w : f.World), Models o.axioms A f w →
    scope.atWorld f w (fun u => ∀ x, o.lhs.eval f u x → o.rhs.eval f u x)

/-- The existing normalizer applies only to necessary axioms. -/
theorem surface_models (o : OWLSource v) (A : List (Assertion v)) {m d}
    (f : Frame (v.sig m) d) (w : f.World) :
    Models o.normalize.axioms A f w ↔
      (∀ u, f.acc w u → ∀ k ∈ o.axioms, k.trueAt f u) ∧ Actual A f w := by
  unfold Models
  apply and_congr_left'
  constructor
  · intro h u hu k hk
    exact (normalize_correct f u k).1 (fun a ha => h u hu a (List.mem_flatMap.mpr ⟨k,hk,ha⟩))
  · intro h u hu k hk
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
    exact (normalize_correct f u a).2 (h u hu a ha) k hk

section Queries
variable (laws : List (Statement v)) (A : List (Assertion v)) {m} (d : DataMap (v.sig m))

/-- Using a SubClassOf conclusion as an extra premise gives exactly the
    same necessary reading. This includes a singleton on the left. -/
theorem subclass_iff (c e : Expr v) :
    Entails ⟨laws,c,e⟩ A .necessary d ↔
      ∀ (f : Frame _ d) w, Models laws A f w → Models (.sub c e :: laws) A f w := by
  constructor
  · intro h f w ok
    refine ⟨fun u hu k hk => ?_,ok.2⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h f w ok u hu
    · exact ok.1 u hu k hk
  · intro h f w ok u hu
    exact (h f w ok).1 u hu _ (List.mem_cons_self ..)

theorem actual_iff (a : Assertion v) :
    Entails ⟨laws,.nom (.inl a.subject),a.type⟩ A .here d ↔
      ∀ (f : Frame _ d) w, Models laws A f w → Models laws (a :: A) f w := by
  constructor
  · intro h f w ok
    refine ⟨ok.1,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h f w ok _ rfl
    · exact ok.2 b hb
  · intro h f w ok x hx
    change x = (f.loc w).name (.inl a.subject) at hx
    subst x
    exact (h f w ok).2 a (List.mem_cons_self ..)

theorem consistency_iff :
    (∃ f : Frame _ d, ∃ w, Models laws A f w) ↔ ¬Entails ⟨laws,.top,.bot⟩ A .here d := by
  constructor
  · rintro ⟨f,w,h⟩ ent
    obtain ⟨x⟩ := f.inhabited w
    exact ent f w h x trivial
  · intro h
    apply Classical.byContradiction
    exact fun bad => h (fun f w ok => False.elim (bad ⟨f,w,ok⟩))

theorem satisfiable_here_iff (c : Expr v) :
    (∃ f : Frame _ d, ∃ w, Models laws A f w ∧ ∃ x, c.eval f w x) ↔
      ¬Entails ⟨laws,c,.bot⟩ A .here d := by
  constructor
  · rintro ⟨f,w,ok,x,hx⟩ ent
    exact ent f w ok x hx
  · intro h
    apply Classical.byContradiction
    exact fun bad => h (fun f w ok x hx => bad ⟨f,w,ok,x,hx⟩)

/-- The same singleton test has two readings, determined by where it is checked. -/
theorem membership_iff (a : Assertion v) (scope) :
    Entails ⟨laws,.nom (.inl a.subject),a.type⟩ A scope d ↔
      ∀ (f : Frame _ d) w, Models laws A f w →
        scope.atWorld f w (fun u => a.type.eval f u ((f.loc u).name (.inl a.subject))) := by
  cases scope <;> simp [Entails,Scope.atWorld,Expr.eval]

theorem necessary_here (o : Source v) (h : Entails o A .necessary d) :
    Entails o A .here d :=
  fun f w ok => h f w ok w (f.refl w)

theorem diamond_mono (c e : Expr v) (h : Entails ⟨laws,c,e⟩ A .necessary d) :
    Entails ⟨laws,.diamond c,.diamond e⟩ A .necessary d := by
  rintro f w ok u hu x ⟨t,ut,y,xy,hc⟩
  exact ⟨t,ut,y,xy,h f w ok t (f.trans hu ut) y hc⟩

end Queries

def guard : List (Assertion v) → Expr v
  | [] => .top
  | a :: as => .conj (.someR .top (.conj (.nom (.inl a.subject)) a.type)) (guard as)

theorem guard_eval (A : List (Assertion v)) {m d} (f : Frame (v.sig m) d) (w x) :
    (guard A).eval f w x ↔ Actual A f w := by
  induction A with
  | nil => simp [guard,Expr.eval,Actual]
  | cons a as ih => simp [guard,Expr.eval,Local.rel,ih,Actual]

/-- Mark a candidate individual *at the destination*. The object crossing
    worlds can be a different individual, present even in a smaller domain. -/
def probe (i : Nat) (c : Expr v) : Expr v :=
  .diamond (.someR .top (.conj (.atom i) c))

def nextAtom : Expr v → Nat
  | .atom i => i+1
  | .conj c e => max (nextAtom c) (nextAtom e)
  | .someR _ c | .diamond c => nextAtom c
  | _ => 0

def fresh (o : Source v) (A : List (Assertion v)) :=
  ((guard A :: o.expressions).map nextAtom).foldr max 0

theorem fresh_bound (o : Source v) (A : List (Assertion v)) (c)
    (hc : c ∈ guard A :: o.expressions) : nextAtom c ≤ fresh o A := by
  unfold fresh
  generalize guard A :: o.expressions = cs at *
  induction cs with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- A single query to the global algorithm. With no actual assertions the
    original query is already exact, including for a vocabulary with no names. -/
def reduce (o : Source v) (A : List (Assertion v)) (scope : Scope) : Source v :=
  match A, scope with
  | [], _ => o
  | _ :: _, .here => {o with lhs := .conj (guard A) o.lhs}
  | _ :: _, .necessary =>
    {o with lhs := .conj (guard A) (probe (fresh o A) o.lhs), rhs := probe (fresh o A) o.rhs}

section Cone
variable {m : Nat} {d : DataMap (v.sig m)} (f : Frame (v.sig m) d)
    (w : f.World) (i : Nat) (interpretAtom : ∀ u, (f.loc u).Obj → Prop)

/-- Restrict to the accessible worlds and assign a fresh atom any local
    interpretation. All expressions below the fresh index are preserved. -/
def cone : Frame (v.sig m) d where
  World := {u : f.World // f.acc w u}
  nonempty := ⟨⟨w,f.refl w⟩⟩
  Object := f.Object
  loc u := { f.loc u.val with atom := fun j x =>
    if j = i then interpretAtom u.val x else (f.loc u.val).atom j x }
  inhabited u := f.inhabited u.val
  place u := f.place u.val
  inj u := f.inj u.val
  rigid u t := f.rigid u.val t.val
  acc u t := f.acc u.val t.val
  refl u := f.refl u.val
  trans := f.trans

private theorem cone_rel (u : (cone f w i interpretAtom).World) :
    ((cone f w i interpretAtom).loc u).rel = (f.loc u.val).rel := by funext r; cases r <;> rfl

private theorem cone_data (u : (cone f w i interpretAtom).World) :
    ((cone f w i interpretAtom).loc u).dataRel = (f.loc u.val).dataRel := by funext r; cases r <;> rfl

theorem cone_eval (c : Expr v) (hc : nextAtom c ≤ i)
    (u : (cone f w i interpretAtom).World) (x) :
    c.eval (cone f w i interpretAtom) u x ↔ c.eval f u.val x := by
  induction c generalizing u x with
  | atom j =>
    change j + 1 ≤ i at hc
    simp [Expr.eval,cone,show j ≠ i by omega]
  | conj c e ih jh =>
    obtain ⟨hc,he⟩ := Nat.max_le.mp hc
    exact and_congr (ih hc u x) (jh he u x)
  | someR r c ih => simp only [Expr.eval,cone_rel,ih hc]; rfl
  | self | dataSome => simp only [Expr.eval,cone_rel,cone_data]
  | diamond c ih =>
    constructor
    · rintro ⟨t,ut,y,xy,yes⟩
      exact ⟨t.val,ut,y,xy,(ih hc t y).mp yes⟩
    · rintro ⟨t,ut,y,xy,yes⟩
      let t' : (cone f w i interpretAtom).World := ⟨t,f.trans u.property ut⟩
      exact ⟨t',ut,y,xy,(ih hc t' y).mpr yes⟩
  | _ => rfl

theorem cone_law (k : Statement v) (hk : ∀ c ∈ k.classes, nextAtom c ≤ i)
    (u : (cone f w i interpretAtom).World) :
    k.trueAt (cone f w i interpretAtom) u ↔ k.trueAt f u.val := by
  cases k <;> simp only [Statement.classes,List.forall_mem_cons] at hk
  case sub c e =>
    simp only [Statement.trueAt,cone_eval f w i interpretAtom c hk.1,cone_eval f w i interpretAtom e hk.2.1]
    rfl
  case range r c => simp only [Statement.trueAt,cone_rel,cone_eval f w i interpretAtom c hk.1]; rfl
  case key c rs ds =>
    simp only [Statement.trueAt,cone_rel,cone_data,cone_eval f w i interpretAtom c hk.1]
    rfl
  all_goals simp only [Statement.trueAt,Ax.holds,cone_rel,cone_data] <;> rfl

end Cone

@[simp] theorem reduce_axioms (o : Source v) (A : List (Assertion v)) (scope) :
    (reduce o A scope).axioms = o.axioms := by
  cases A <;> cases scope <;> rfl

/-- Soundness and completeness of the query transformation. A necessary
    inclusion must hold also at successors where the actual facts may fail. -/
theorem reduction (o : Source v) (A : List (Assertion v)) (scope) {m}
    (d : DataMap (v.sig m)) :
    Entails o A scope d ↔ ¬∃ f : Frame _ d, (reduce o A scope).counter f := by
  constructor
  · rintro entail ⟨f,laws,w,x,hx,nx⟩
    rw [reduce_axioms] at laws
    apply nx
    have useAt := fun (actual : Actual A f w) =>
      entail f w ⟨fun u _ => laws u,actual⟩
    cases A with
    | nil =>
      have h := useAt (by simp [Actual])
      cases scope with
      | here => exact h x hx
      | necessary => exact h w (f.refl w) x hx
    | cons a as =>
      cases scope with
      | here => exact useAt ((guard_eval _ f w x).mp hx.1) x hx.2
      | necessary =>
        have h := useAt ((guard_eval _ f w x).mp hx.1)
        obtain ⟨u,wu,y,xy,z,edge,tag,hz⟩ := hx.2
        exact ⟨u,wu,y,xy,z,edge,tag,h u wu z hz⟩
  · intro noCounter f w model
    let i := fresh o A
    let interpretAtom := fun u x => ¬o.rhs.eval f u x
    let g := cone f w i interpretAtom
    let root : g.World := ⟨w,f.refl w⟩
    have old := cone_eval f w i interpretAtom
    have left := old o.lhs (fresh_bound o A _ (by simp [Source.expressions]))
    have right := old o.rhs (fresh_bound o A _ (by simp [Source.expressions]))
    have facts (x) : (guard A).eval g root x :=
      (old (guard A) (fresh_bound o A _ (List.mem_cons_self ..)) root x).mpr
        ((guard_eval A f w x).mpr model.2)
    have laws (u : g.World) (k) (hk : k ∈ (reduce o A scope).axioms) : k.trueAt g u := by
      rw [reduce_axioms] at hk
      have bound (c) (hc : c ∈ k.classes) : nextAtom c ≤ i :=
        fresh_bound o A c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k,hk,hc⟩))))
      exact (cone_law f w i interpretAtom k bound u).mpr (model.1 u.val u.property k hk)
    have test (u : g.World) (x) (h : (reduce o A scope).lhs.eval g u x) :
        (reduce o A scope).rhs.eval g u x := by
      apply Classical.byContradiction
      intro bad
      exact noCounter ⟨g,laws,u,x,h,bad⟩
    cases A with
    | nil =>
      have every (u : g.World) (x) (h : o.lhs.eval f u.val x) : o.rhs.eval f u.val x :=
        (right u x).mp (test u x ((left u x).mpr h))
      cases scope with
      | here => exact every root
      | necessary => exact fun u hu => every ⟨u,hu⟩
    | cons a as =>
      cases scope with
      | here =>
        exact fun x h => (right root x).mp (test root x ⟨facts x,(left root x).mpr h⟩)
      | necessary =>
        intro u hu z hz
        apply Classical.byContradiction
        intro bad
        let dest : g.World := ⟨u,hu⟩
        let x := (f.loc w).name (.inl a.subject)
        let y := (f.loc u).name (.inl a.subject)
        have tag : (g.loc dest).atom i z := by
          simpa only [g,cone,dest,if_pos rfl] using bad
        have h := test root x ⟨facts x,dest,hu,y,f.rigid w u a.subject,z,trivial,tag,
          (left dest z).mpr hz⟩
        obtain ⟨t,_,_,_,b,_,marked,yes⟩ := h
        have no : ¬o.rhs.eval f t.val b := by
          change (g.loc t).atom i b at marked
          simpa only [g,cone,if_pos rfl] using marked
        exact no ((right t b).mp yes)

end ModalEL.Pointed
