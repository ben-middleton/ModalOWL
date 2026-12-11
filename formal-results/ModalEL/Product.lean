import ModalEL.Queries

/-! Binary products for finite ordinary EL tests. Data values can be encoded
separately per object except at named subjects, which use one common finite pool.
This avoids a downward Löwenheim–Skolem argument or a countability assumption. -/
namespace ModalEL
variable {s : Sig} {d : DataMap s}

abbrev Requests (s : Sig) := List (DRole × DR s)

def Concept.requests : Concept s → Requests s
  | .conj a b => a.requests ++ b.requests
  | .someR _ c => c.requests
  | .dataSome r t => [(r,t)]
  | _ => []

def Ax.requests : Ax s → Requests s
  | .sub c e => c.requests ++ e.requests
  | .range _ c | .key c _ _ => c.requests
  | _ => []

def names (s : Sig) : List (Name s) :=
  (List.finRange s.rigid).map .inl ++ (List.finRange s.flexible).map .inr

@[simp] theorem mem_names (a : Name s) : a ∈ names s := by cases a <;> simp [names]

namespace DataWitness

private noncomputable def chosen (l : Local s d) (x : l.Obj) (q : DRole × DR s) :
    Option d.Val := by
  classical
  exact if h : ∃ v, l.dataRel q.1 x v ∧ q.2.holds d v then some h.choose else none

noncomputable def pool (req : Requests s) (l : Local s d) (x : l.Obj) : List d.Val := by
  classical
  let takeAt (y : l.Obj) := req.filterMap (chosen l y)
  exact if ∃ a, x = l.name a then (names s).flatMap (fun a => takeAt (l.name a)) else takeAt x

theorem pool_named (req : Requests s) (l : Local s d) (a b) :
    pool req l (l.name a) = pool req l (l.name b) := by
  classical
  have yes (i : Name s) : ∃ j, l.name i = l.name j := ⟨i,rfl⟩
  simp [pool,yes]

theorem pool_witness (req : Requests s) (l : Local s d) (x) (r t)
    (hm : (r,t) ∈ req) (h : ∃ v, l.dataRel r x v ∧ t.holds d v) :
    ∃ v ∈ pool req l x, l.dataRel r x v ∧ t.holds d v := by
  classical
  have chosen_h : chosen l x (r,t) = some h.choose := by simp [chosen,h]
  have mem := List.mem_filterMap.mpr ⟨(r,t),hm,chosen_h⟩
  refine ⟨h.choose,?_,h.choose_spec⟩
  unfold pool
  split
  · obtain ⟨a,ha⟩ := ‹∃ a, x = l.name a›
    exact List.mem_flatMap.mpr ⟨a,mem_names a,ha ▸ mem⟩
  · exact mem

noncomputable def position {α : Type} (ps : List α) (v : α) : Nat := by
  classical
  exact if h : v ∈ ps then (List.mem_iff_getElem.mp h).choose else 0

theorem at_position {α : Type} {ps : List α} {v : α} (h : v ∈ ps) :
    ps[position ps v]? = some v := by
  have e := (List.mem_iff_getElem.mp h).choose_spec
  simp [position,h,e.1,e.2]

end DataWitness
open DataWitness

private noncomputable def code (d : DataMap s) (ps : List (d.Val × d.Val))
    (v : d.Val × d.Val) : d.Val := by
  classical
  exact if h : ∃ i, v = (d.lit i, d.lit i) then d.lit h.choose
    else d.spare ((d.tag v.1).common (d.tag v.2)) (position ps v)

private theorem diagonal (ps) (i : Lit s) : code d ps (d.lit i,d.lit i) = d.lit i := by
  classical
  have h : ∃ j, (d.lit i,d.lit i) = (d.lit j,d.lit j) := ⟨i,rfl⟩
  exact (dif_pos h).trans (congrArg Prod.fst h.choose_spec).symm

private theorem code_lit (ps) (v) (i : Lit s) :
    code d ps v = d.lit i ↔ v = (d.lit i, d.lit i) := by
  classical
  constructor
  · unfold code
    split
    · rename_i h
      intro hi
      exact h.choose_spec.trans (congrArg (fun z => (z,z)) hi)
    · intro hi; exact False.elim (d.spare_fresh _ _ _ hi)
  · rintro rfl; exact diagonal ps i

private theorem code_inj (ps) {v u : d.Val × d.Val} (hv : v ∈ ps) (hu : u ∈ ps)
    (h : code d ps v = code d ps u) : v = u := by
  classical
  by_cases ev : ∃ i, v = (d.lit i, d.lit i)
  · obtain ⟨i,rfl⟩ := ev
    exact ((code_lit _ _ _).1 (h.symm.trans (diagonal ps i))).symm
  by_cases eu : ∃ i, u = (d.lit i, d.lit i)
  · obtain ⟨i,rfl⟩ := eu
    exact (code_lit _ _ _).1 (h.trans (diagonal ps i))
  simp only [code,dif_neg ev,dif_neg eu] at h
  have ix := d.spare_inj h
  have get := congrArg (fun i => ps[i]?) ix
  simpa only [at_position hv, at_position hu, Option.some.injEq] using get

private theorem code_range (ps) (t : DR s) (v) :
    t.holds d (code d ps v) ↔ t.holds d v.1 ∧ t.holds d v.2 := by
  induction t with
  | base t =>
    classical
    unfold code
    split
    · rename_i h
      simp only [congrArg Prod.fst h.choose_spec, congrArg Prod.snd h.choose_spec, and_self]
    · simp [DR.holds,d.spare_tag,Tag.common_spec]
  | one i => simp [DR.holds,code_lit,Prod.ext_iff]
  | inter a b ia ib => simp only [DR.holds,ia,ib]; exact and_and_and_comm

namespace Product
variable (req : Requests s) (l r : Local s d)

private noncomputable def pairs (x : l.Obj × r.Obj) :=
  (pool req l x.1).flatMap (fun a => (pool req r x.2).map (fun b => (a,b)))

private theorem mem_pairs {x : l.Obj × r.Obj} {a b} :
    (a,b) ∈ pairs req l r x ↔ a ∈ pool req l x.1 ∧ b ∈ pool req r x.2 := by
  simp [pairs]

private theorem pairs_named (a b : Name s) :
    pairs req l r (l.name a,r.name a) = pairs req l r (l.name b,r.name b) := by
  simp only [pairs, pool_named req l a b, pool_named req r a b]

noncomputable def model : Local s d where
  Obj := l.Obj × r.Obj
  name a := (l.name a,r.name a)
  named x := ∃ a, x = (l.name a,r.name a)
  named_ok a := ⟨a,rfl⟩
  atom i x := l.atom i x.1 ∧ r.atom i x.2
  op k x y := l.op k x.1 y.1 ∧ r.op k x.2 y.2
  dp k x z := ∃ v ∈ pairs req l r x, z = code d (pairs req l r x) v ∧
    l.dp k x.1 v.1 ∧ r.dp k x.2 v.2
  proxy i x := l.proxy i x.1 ∧ r.proxy i x.2

theorem rel (k x y) : (model req l r).rel k x y ↔ l.rel k x.1 y.1 ∧ r.rel k x.2 y.2 := by
  cases k <;> simp [model, Local.rel]

theorem dataRel (k x z) : (model req l r).dataRel k x z ↔
    ∃ v ∈ pairs req l r x, z = code d (pairs req l r x) v ∧
    l.dataRel k x.1 v.1 ∧ r.dataRel k x.2 v.2 := by
  cases k <;> simp [Local.dataRel, model]

theorem concept (c : Concept s) (h : ∀ q ∈ c.requests, q ∈ req) (x) :
    c.holds (model req l r) x ↔ c.holds l x.1 ∧ c.holds r x.2 := by
  induction c generalizing x with
  | top | bot | atom | proxy | nom => simp [Concept.holds,model,Prod.ext_iff]
  | self => exact rel ..
  | conj a b ia ib =>
    simp only [Concept.requests,List.forall_mem_append] at h
    simp only [Concept.holds,ia h.1,ib h.2]
    exact and_and_and_comm
  | someR k c ih =>
    constructor
    · rintro ⟨y,he,hc⟩
      exact ⟨⟨_,((rel ..).1 he).1,((ih h _).1 hc).1⟩,⟨_,((rel ..).1 he).2,((ih h _).1 hc).2⟩⟩
    · rintro ⟨⟨a,ha,ca⟩,⟨b,hb,cb⟩⟩
      exact ⟨(a,b),(rel req l r k x (a,b)).2 ⟨ha,hb⟩,(ih h (a,b)).2 ⟨ca,cb⟩⟩
  | dataSome k t =>
    constructor
    · rintro ⟨z,hz,ht⟩
      obtain ⟨v,_,rfl,ha,hb⟩ := (dataRel ..).1 hz
      exact ⟨⟨_,ha,((code_range ..).1 ht).1⟩,⟨_,hb,((code_range ..).1 ht).2⟩⟩
    · rintro ⟨ha,hb⟩
      have hm := h (k,t) (List.mem_cons_self ..)
      obtain ⟨a,ma,ea,ca⟩ := pool_witness req l x.1 k t hm ha
      obtain ⟨b,mb,eb,cb⟩ := pool_witness req r x.2 k t hm hb
      exact ⟨_,(dataRel req l r k x _).2 ⟨(a,b),(mem_pairs ..).2 ⟨ma,mb⟩,rfl,ea,eb⟩,
        (code_range _ t (a,b)).2 ⟨ca,cb⟩⟩

theorem path (ks x y) (h : walk (model req l r).rel ks x y) :
    walk l.rel ks x.1 y.1 ∧ walk r.rel ks x.2 y.2 := by
  induction ks generalizing x y with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨z,hz,hy⟩ := h
    have both := (rel ..).1 hz
    exact ⟨⟨z.1,both.1,(ih z y hy).1⟩,⟨z.2,both.2,(ih z y hy).2⟩⟩

theorem law (a : Ax s) (cover : ∀ q ∈ a.requests, q ∈ req) (hl : a.holds l) (hr : a.holds r) :
    a.holds (model req l r) := by
  cases a with
  | sub c e =>
    simp only [Ax.requests,List.forall_mem_append] at cover
    intro x hx
    obtain ⟨ha,hb⟩ := (concept req l r c cover.1 x).1 hx
    exact (concept req l r e cover.2 x).2 ⟨hl _ ha,hr _ hb⟩
  | chain ks k =>
    intro x y h
    exact (rel ..).2 ⟨hl _ _ (path req l r ks x y h).1,hr _ _ (path req l r ks x y h).2⟩
  | equivRoles rs =>
    intro a ha b hb x y edge
    exact (rel ..).2 ⟨hl a ha b hb _ _ ((rel ..).1 edge).1,hr a ha b hb _ _ ((rel ..).1 edge).2⟩
  | range k c =>
    intro x y h
    exact (concept req l r c cover y).2 ⟨hl _ _ ((rel ..).1 h).1,hr _ _ ((rel ..).1 h).2⟩
  | dsub k j =>
    intro x z h
    obtain ⟨v,hm,hz,ha,hb⟩ := (dataRel ..).1 h
    exact (dataRel ..).2 ⟨v,hm,hz,hl _ _ ha,hr _ _ hb⟩
  | drange k t =>
    intro x z h
    obtain ⟨v,_,rfl,ha,hb⟩ := (dataRel ..).1 h
    exact (code_range ..).2 ⟨hl _ _ ha,hr _ _ hb⟩
  | functional k =>
    intro x z u hz hu
    obtain ⟨v,_,rfl,ha,hb⟩ := (dataRel ..).1 hz
    obtain ⟨w,_,rfl,ea,eb⟩ := (dataRel ..).1 hu
    exact congrArg _ (Prod.ext (hl _ _ _ ha ea) (hr _ _ _ hb eb))
  | key c ks ds =>
    intro x y hx hy nx ny objects data
    obtain ⟨a,rfl⟩ := nx
    obtain ⟨b,rfl⟩ := ny
    have samePools := pairs_named req l r a b
    have objBoth (k) (hk : k ∈ ks) :
        (∃ z, l.named z ∧ l.rel k (l.name a) z ∧ l.rel k (l.name b) z) ∧
        (∃ z, r.named z ∧ r.rel k (r.name a) z ∧ r.rel k (r.name b) z) := by
      obtain ⟨z,⟨u,rfl⟩,az,bz⟩ := objects k hk
      exact And.intro
        (show ∃ z, l.named z ∧ l.rel k (l.name a) z ∧ l.rel k (l.name b) z from
          ⟨_,l.named_ok u,((rel ..).1 az).1,((rel ..).1 bz).1⟩)
        (show ∃ z, r.named z ∧ r.rel k (r.name a) z ∧ r.rel k (r.name b) z from
          ⟨_,r.named_ok u,((rel ..).1 az).2,((rel ..).1 bz).2⟩)
    have dataBoth (k) (hk : k ∈ ds) :
        (∃ z, l.dataRel k (l.name a) z ∧ l.dataRel k (l.name b) z) ∧
        (∃ z, r.dataRel k (r.name a) z ∧ r.dataRel k (r.name b) z) := by
      obtain ⟨z,az,bz⟩ := data k hk
      obtain ⟨v,hv,ev,va,vb⟩ := (dataRel ..).1 az
      obtain ⟨w,hw,ew,wa,wb⟩ := (dataRel ..).1 bz
      rw [samePools] at ev hv
      have eq := code_inj _ hv hw (ev.symm.trans ew)
      subst w
      exact And.intro (show ∃ z, l.dataRel k (l.name a) z ∧ l.dataRel k (l.name b) z from ⟨_,va,wa⟩)
        (show ∃ z, r.dataRel k (r.name a) z ∧ r.dataRel k (r.name b) z from ⟨_,vb,wb⟩)
    have ca := (concept req l r c cover _).1 hx
    have cb := (concept req l r c cover _).1 hy
    exact Prod.ext (hl _ _ ca.1 cb.1 (l.named_ok a) (l.named_ok b)
      (fun k hk => (objBoth k hk).1) (fun k hk => (dataBoth k hk).1))
      (hr _ _ ca.2 cb.2 (r.named_ok a) (r.named_ok b)
      (fun k hk => (objBoth k hk).2) (fun k hk => (dataBoth k hk).2))

end Product
end ModalEL
