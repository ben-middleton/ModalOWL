import ModalEL.Profile
import ModalEL.Ordinary

namespace ModalEL

/-- OWL 2 EL section 2.2.6. A range can be imposed directly or inherited along
a path of ordinary, single-property SubObjectPropertyOf axioms. -/
inductive Imposes {α : Type} (chain : List Role → Role → Prop) (range : Role → α → Prop) :
    Role → α → Prop
  | here {r c} : range r c → Imposes chain range r c
  | via {r q c} : chain [r] q → Imposes chain range q c → Imposes chain range r c

def RangeCondition {α : Type} (chain : List Role → Role → Prop) (range : Role → α → Prop) :=
  ∀ (pre : List Role) last sup c, pre ≠ [] → chain (pre ++ [last]) sup →
    Imposes chain range sup c → Imposes chain range last c

private theorem imposed_image {α β : Type} {c₁ c₂ : List Role → Role → Prop}
    {r₁ : Role → α → Prop} {r₂ : Role → β → Prop} {f : α → β}
    (cs : ∀ rs q, c₂ rs q ↔ c₁ rs q) (rs : ∀ q b, r₂ q b ↔ ∃ a, r₁ q a ∧ f a = b)
    (q b) : Imposes c₂ r₂ q b ↔ ∃ a, Imposes c₁ r₁ q a ∧ f a = b := by
  constructor
  · intro h
    induction h with
    | here h =>
      obtain ⟨a,ha,eq⟩ := (rs ..).1 h
      exact ⟨a,.here ha,eq⟩
    | via step _ ih =>
      obtain ⟨a,ha,eq⟩ := ih
      exact ⟨a,.via ((cs ..).1 step) ha,eq⟩
  · rintro ⟨a,ha,rfl⟩
    induction ha with
    | here h => exact .here ((rs ..).2 ⟨_,h,rfl⟩)
    | via step _ ih => exact .via ((cs ..).2 step) ih

def Source.rangeOK (o : Source v) := RangeCondition
  (fun rs r => Statement.chain rs r ∈ o.axioms) (fun r c => Statement.range r c ∈ o.axioms)

def queryRangeOK {s} (q : List (Ax s)) := RangeCondition
  (fun rs r => Ax.chain rs r ∈ q) (fun r c => Ax.range r c ∈ q)

private def encodedBase (o : Source v) := o.compile.axioms.map (Ax.mapConcept Concept.shift)

private theorem base_chain (o : Source v) (rs r) :
    Ax.chain rs r ∈ encodedBase o ↔ Statement.chain rs r ∈ o.axioms := by
  unfold encodedBase Source.compile
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
    cases a <;> simp_all [Statement.lower,Ax.mapConcept]
  · intro h
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩

private theorem base_range (o : Source v) (r c) :
    Ax.range r c ∈ encodedBase o ↔ ∃ e, Statement.range r e ∈ o.axioms ∧ (e.flat o.table).shift = c := by
  unfold encodedBase Source.compile
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
    cases a <;> simp_all [Statement.lower,Ax.mapConcept]
    exact ⟨_,ha,eq.2⟩
  · rintro ⟨e,h,rfl⟩
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩

theorem range_condition_preserved (o : Source v) (valid : o.rangeOK) (p : Role → Prop)
    (safe : ∀ c ∈ o.expressions, c.safe p) (fs k q)
    (mem : q ∈ (requestsFor o.compile fs k).queries) : queryRangeOK q := by
  obtain ⟨inc,extra⟩ := profile_preservation o p safe fs k q mem
  have unchanged (a) (h : ¬Extra p a) : a ∈ q ↔ a ∈ encodedBase o :=
    ⟨fun ha => (extra a ha).resolve_right h,inc a⟩
  have cs (rs r) := (unchanged (.chain rs r) id).trans (base_chain o rs r)
  have rs (r c) := (unchanged (.range r c) id).trans (base_range o r c)
  intro pre last sup c hp hchain hRange
  obtain ⟨e,imposed,eq⟩ := (imposed_image cs rs sup c).1 hRange
  exact (imposed_image cs rs last c).2 ⟨e,valid pre last sup e hp ((cs ..).1 hchain) imposed,eq⟩

/-- For the polynomial-time bound, test range inheritance after expanding each
EquivalentObjectProperties list into all its single-property inclusions.
This does not insert any new chain of length two or more. -/
def expandedChains (chain : List Role → Role → Prop) (equiv : List Role → Prop)
    (rs : List Role) (r : Role) :=
  chain rs r ∨ ∃ a es, rs = [a] ∧ equiv es ∧ a ∈ es ∧ r ∈ es

def Source.expandedRangeOK (o : Source v) := RangeCondition
  (expandedChains (fun rs r => Statement.chain rs r ∈ o.axioms)
    (fun es => Statement.equivRoles es ∈ o.axioms))
  (fun r c => Statement.range r c ∈ o.axioms)

def queryExpandedRangeOK {s} (q : List (Ax s)) := RangeCondition
  (expandedChains (fun rs r => Ax.chain rs r ∈ q) (fun es => Ax.equivRoles es ∈ q))
  (fun r c => Ax.range r c ∈ q)

theorem equivalence_as_inclusions {s d} (l : Local s d) (es : List Role) :
    (Ax.equivRoles es).holds l ↔ ∀ r ∈ es, ∀ t ∈ es, (Ax.chain [r] t).holds l := by
  simp [Ax.holds,walk]

private theorem expanded_image {α β : Type} {c₁ c₂ : List Role → Role → Prop}
    {e₁ e₂ : List Role → Prop} {r₁ : Role → α → Prop} {r₂ : Role → β → Prop} {f : α → β}
    (cs : ∀ rs q, c₂ rs q ↔ c₁ rs q) (es : ∀ rs, e₂ rs ↔ e₁ rs)
    (rs : ∀ q b, r₂ q b ↔ ∃ a, r₁ q a ∧ f a = b)
    (valid : RangeCondition (expandedChains c₁ e₁) r₁) :
    RangeCondition (expandedChains c₂ e₂) r₂ := by
  have steps (ks q) : expandedChains c₂ e₂ ks q ↔ expandedChains c₁ e₁ ks q := by
    simp only [expandedChains,cs,es]
  intro pre last sup b hp hchain hr
  obtain ⟨a,ha,eq⟩ := (imposed_image steps rs sup b).1 hr
  exact (imposed_image steps rs last b).2 ⟨a,valid pre last sup a hp ((steps ..).1 hchain) ha,eq⟩

theorem expanded_range_preserved (o : Source v) (valid : o.expandedRangeOK) (p : Role → Prop)
    (safe : ∀ c ∈ o.expressions, c.safe p) (fs k q)
    (mem : q ∈ (requestsFor o.compile fs k).queries) : queryExpandedRangeOK q := by
  obtain ⟨inc,extra⟩ := profile_preservation o p safe fs k q mem
  have unchanged (a) (h : ¬Extra p a) : a ∈ q ↔ a ∈ encodedBase o :=
    ⟨fun ha => (extra a ha).resolve_right h,inc a⟩
  refine expanded_image (f := fun c : Expr v => (c.flat o.table).shift)
    (fun rs r => (unchanged (.chain rs r) id).trans (base_chain o rs r)) ?_
    (fun r c => (unchanged (.range r c) id).trans (base_range o r c)) valid
  intro es
  rw [unchanged (.equivRoles es) id]
  unfold encodedBase Source.compile
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
    cases a <;> simp_all [Statement.lower,Ax.mapConcept]
  · intro h
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩

private theorem export_roles {s} (q : List (Ax s)) :
    (∀ rs r, Ax.chain rs r ∈ SingleAlphabet.exportQuery q ↔ Ax.chain rs r ∈ q) ∧
    (∀ es, Ax.equivRoles es ∈ SingleAlphabet.exportQuery q ↔ Ax.equivRoles es ∈ q) ∧
    (∀ r b, Ax.range r b ∈ SingleAlphabet.exportQuery q ↔
      ∃ a, Ax.range r a ∈ q ∧ SingleAlphabet.encode a = b) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intros
    simp only [SingleAlphabet.exportQuery,List.mem_map]
    constructor
    · rintro ⟨a,ha,eq⟩
      cases a <;> simp_all [Ax.mapConcept] <;> exact ⟨_,ha,eq.2⟩
  · exact fun h => ⟨_,h,rfl⟩
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨c,h,rfl⟩
    exact ⟨_,h,rfl⟩

theorem export_literal_range {s} (q : List (Ax s)) (valid : queryRangeOK q) :
    queryRangeOK (SingleAlphabet.exportQuery q) := by
  obtain ⟨cs,_,rs⟩ := export_roles q
  intro pre last sup b hp hchain hr
  obtain ⟨a,ha,eq⟩ := (imposed_image cs rs sup b).1 hr
  exact (imposed_image cs rs last b).2 ⟨a,valid pre last sup a hp ((cs ..).1 hchain) ha,eq⟩

theorem export_expanded_range {s} (q : List (Ax s)) (valid : queryExpandedRangeOK q) :
    queryExpandedRangeOK (SingleAlphabet.exportQuery q) := by
  obtain ⟨cs,es,rs⟩ := export_roles q
  exact expanded_image cs es rs valid

end ModalEL
