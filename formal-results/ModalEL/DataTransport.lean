import ModalEL.Product

/-! Ordinary satisfiability is independent of the choice of data domain among
maps with the same decoded literals and sufficient values of each exact type. -/
namespace ModalEL
namespace DataTransport
open DataWitness
variable {s : Sig} (d e : DataMap s)

def Agree := ∀ i : Lit s, d.tag (d.lit i) = e.tag (e.lit i)

private noncomputable def encode (ps : List d.Val) (v : d.Val) : e.Val := by
  classical
  exact if h : ∃ i, v = d.lit i then e.lit h.choose else e.spare (d.tag v) (position ps v)

private theorem fixed (ps) (i : Lit s) : encode d e ps (d.lit i) = e.lit i := by
  have h : ∃ j, d.lit i = d.lit j := ⟨i,rfl⟩
  exact (dif_pos h).trans (congrArg e.lit (d.lit_inj h.choose_spec).symm)

private theorem singleton (ps v) (i : Lit s) : encode d e ps v = e.lit i ↔ v = d.lit i := by
  constructor
  · unfold encode
    split
    · rename_i h
      intro eq; exact h.choose_spec.trans (congrArg d.lit (e.lit_inj eq))
    · intro eq; exact False.elim (e.spare_fresh _ _ _ eq)
  · rintro rfl; exact fixed ..

private theorem injectiveOn (ps) {v u : d.Val} (hv : v ∈ ps) (hu : u ∈ ps)
    (eq : encode d e ps v = encode d e ps u) : v = u := by
  classical
  by_cases hl : ∃ i, v = d.lit i
  · obtain ⟨i,rfl⟩ := hl
    exact ((singleton ..).1 (eq.symm.trans (fixed _ _ ps i))).symm
  by_cases hr : ∃ i, u = d.lit i
  · obtain ⟨i,rfl⟩ := hr
    exact (singleton ..).1 (eq.trans (fixed _ _ ps i))
  simp only [encode,dif_neg hl,dif_neg hr] at eq
  have h := congrArg (fun i => ps[i]?) (e.spare_inj eq)
  simpa only [at_position hv,at_position hu,Option.some.injEq] using h

private theorem preservesRange (same : Agree d e) (ps) (t : DR s) (v) :
    t.holds e (encode d e ps v) ↔ t.holds d v := by
  induction t with
  | base t =>
    unfold encode
    split
    · rename_i h
      change (e.tag (e.lit h.choose)).inRange t ↔ (d.tag v).inRange t
      exact iff_of_eq (congrArg (fun tag => tag.inRange t)
        ((same h.choose).symm.trans (congrArg d.tag h.choose_spec).symm))
    · simp only [DR.holds,e.spare_tag]
  | one i => exact singleton ..
  | inter a b ih jh => exact and_congr ih jh

variable (req : Requests s) (l : Local s d)

private noncomputable def model : Local s e where
  Obj := l.Obj
  atom := l.atom
  name := l.name
  named x := ∃ i, x = l.name i
  named_ok i := ⟨i,rfl⟩
  op := l.op
  proxy := l.proxy
  dp r x z := ∃ v ∈ pool req l x, z = encode d e (pool req l x) v ∧ l.dp r x v

private theorem rel : (model d e req l).rel = l.rel := by funext k; cases k <;> rfl

private theorem dataRel (k x z) : (model d e req l).dataRel k x z ↔
    ∃ v ∈ pool req l x, z = encode d e (pool req l x) v ∧ l.dataRel k x v := by
  cases k <;> simp [Local.dataRel,model]

private theorem concept (same : Agree d e) (c : Concept s) (h : ∀ q ∈ c.requests, q ∈ req) (x) :
    c.holds (model d e req l) x ↔ c.holds l x := by
  induction c generalizing x with
  | top | bot | atom | proxy | nom => rfl
  | self => simp only [Concept.holds,rel]
  | conj c b ih jh =>
    simp only [Concept.requests,List.forall_mem_append] at h
    exact and_congr (ih h.1 _) (jh h.2 _)
  | someR k c ih => simp only [Concept.holds,rel,ih h]; rfl
  | dataSome k t =>
    constructor
    · rintro ⟨z,hz,ht⟩
      obtain ⟨v,_,rfl,hv⟩ := (dataRel ..).1 hz
      exact ⟨v,hv,(preservesRange _ _ same ..).1 ht⟩
    · intro he
      obtain ⟨v,hv,edge,ht⟩ := pool_witness req l x k t (h _ (List.mem_cons_self ..)) he
      exact ⟨_,(dataRel ..).2 ⟨v,hv,rfl,edge⟩,(preservesRange _ _ same ..).2 ht⟩

private theorem law (same : Agree d e) (a : Ax s) (cover : ∀ q ∈ a.requests, q ∈ req)
    (valid : a.holds l) : a.holds (model d e req l) := by
  cases a with
  | sub c b =>
    simp only [Ax.requests,List.forall_mem_append] at cover
    exact fun x hx => (concept _ _ _ _ same b cover.2 x).2
      (valid x ((concept _ _ _ _ same c cover.1 x).1 hx))
  | chain ks k => simpa only [Ax.holds,rel] using valid
  | equivRoles rs => simpa only [Ax.holds,rel] using valid
  | range k c =>
    intro x y h
    rw [rel] at h
    exact (concept _ _ _ _ same c cover y).2 (valid x y h)
  | dsub k j =>
    intro x z hz
    obtain ⟨v,hv,eq,edge⟩ := (dataRel ..).1 hz
    exact (dataRel ..).2 ⟨v,hv,eq,valid _ _ edge⟩
  | drange k t =>
    intro x z hz
    obtain ⟨v,_,rfl,edge⟩ := (dataRel ..).1 hz
    exact (preservesRange _ _ same ..).2 (valid x v edge)
  | functional k =>
    intro x z u hz hu
    obtain ⟨v,_,rfl,hv⟩ := (dataRel ..).1 hz
    obtain ⟨b,_,rfl,hb⟩ := (dataRel ..).1 hu
    exact congrArg _ (valid x v b hv hb)
  | key c ks ds =>
    rintro x y hx hy ⟨i,rfl⟩ ⟨j,rfl⟩ objects values
    apply valid _ _ ((concept _ _ _ _ same c cover _).1 hx) ((concept _ _ _ _ same c cover _).1 hy)
      (l.named_ok i) (l.named_ok j)
    · intro k hk
      obtain ⟨z,⟨w,rfl⟩,az,bz⟩ := objects k hk
      rw [rel] at az bz
      exact ⟨_,l.named_ok w,az,bz⟩
    · intro k hk
      obtain ⟨z,az,bz⟩ := values k hk
      obtain ⟨v,hv,ev,va⟩ := (dataRel ..).1 az
      obtain ⟨u,hu,eu,ub⟩ := (dataRel ..).1 bz
      rw [pool_named req l i j] at hv ev
      have eq := injectiveOn d e _ hv hu (ev.symm.trans eu)
      exact ⟨v,va,eq ▸ ub⟩

private theorem transport (same : Agree d e) (as : List (Ax s)) (h : Consistent d as) :
    Consistent e as := by
  obtain ⟨l,inh,hl⟩ := h
  let req := as.flatMap Ax.requests
  exact ⟨model d e req l,inh,fun a ha => law _ _ _ _ same a
    (fun q hq => List.mem_flatMap.mpr ⟨a,ha,hq⟩) (hl a ha)⟩

theorem consistency_equiv (same : Agree d e) (as : List (Ax s)) :
    Consistent d as ↔ Consistent e as :=
  ⟨transport d e same as,transport e d (fun i => (same i).symm) as⟩

end DataTransport
end ModalEL
