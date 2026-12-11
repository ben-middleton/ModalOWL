import ModalEL.Verification

/-! Preservation of the ordinary profile's global side conditions. The queried
ontology contains the entire uniformly renamed core and adds only subclass
axioms. Any allowed set of self roles is preserved; no new range requirement or
role inclusion can be introduced by the generated tests. -/
namespace ModalEL
variable {s : Sig} {v : Vocabulary}
def Concept.safe (simple : Role → Prop) : Concept s → Prop
  | .conj c e => c.safe simple ∧ e.safe simple
  | .someR _ c => c.safe simple | .self r => simple r | _ => True

def Expr.safe (simple : Role → Prop) : Expr v → Prop
  | .conj c e => c.safe simple ∧ e.safe simple
  | .someR _ c | .diamond c => c.safe simple | .self r => simple r | _ => True

private theorem flat_safe (tab : List (Expr v)) (simple) (c : Expr v) (h : c.safe simple) :
    (c.flat tab).safe simple := by
  induction c with
  | conj c e ih jh => exact ⟨ih h.1,jh h.2⟩
  | diamond c => simp only [Expr.flat]; split <;> trivial
  | someR r c ih => exact ih h
  | _ => exact h

private theorem filler_safe (simple) (c : Expr v) (h : c.safe simple) {b} (hb : b ∈ c.fillers) :
    b.safe simple := by
  induction c with
  | conj c e ih jh =>
    rcases List.mem_append.mp hb with h'|h'
    · exact ih h.1 h'
    · exact jh h.2 h'
  | someR _ c ih => exact ih h hb
  | diamond c ih =>
    rcases List.mem_cons.mp hb with rfl|h'
    · exact h
    · exact ih h h'
  | _ => contradiction

@[simp] private theorem shift_safe (p) (c : Concept s) : c.shift.safe p ↔ c.safe p := by
  induction c <;> simp_all [Concept.shift,Concept.safe]

def Extra (p : Role → Prop) : Ax s → Prop
  | .sub c e => c.safe p ∧ e.safe p
  | _ => False

@[simp] private theorem extra_shift (p) (k : Ax s) :
    Extra p (k.mapConcept Concept.shift) ↔ Extra p k := by
  cases k <;> simp [Extra,Ax.mapConcept]

private theorem safe_tag (p) (t : Options s) : (tagC t).safe p := by cases t <;> trivial
private theorem safe_row (p) (r : Row s) : r.concept.safe p := by cases r <;> simp [Row.concept,
  atName,everywhereSome,Concept.safe]
private theorem safe_obs (p) (q : Obs s) : q.concept.safe p := by
  cases q <;> simp [Obs.concept,everywhereSome,atName,guardC,Concept.safe,safe_tag,safe_row]
private theorem extra_common (p) (k : Common s) : Extra p k.ax := by
  cases k <;> simp [Common.ax,Extra,Concept.safe,guardC,safe_tag,safe_row]

def ExtendsByGCI (p : Role → Prop) (base query : List (Ax s)) :=
  (∀ k ∈ base, k ∈ query) ∧ ∀ k ∈ query, k ∈ base ∨ Extra p k

private def Trial.safeOver (p : Role → Prop) (base : List (Ax s)) (t : Trial s) :=
  ExtendsByGCI p base t.laws ∧ (∀ c ∈ t.yes, c.safe p) ∧ ∀ c ∈ t.no, c.safe p

private theorem seed_safe (o : Input s) (fs) (t : Seed s) (p) (bd : ∀ i, (o.body i).safe p)
    (lhs : o.lhs.safe p) (rhs : o.rhs.safe p) : (asTrial o fs t).safeOver p o.axioms := by
  have law : ∀ k ∈ fs.filterMap Fact.toAx, Extra p k := by
    intro k hk
    obtain ⟨f,_,e⟩ := List.mem_filterMap.mp hk
    cases f with
    | law z => cases e; exact extra_common p z
    | active | clash => cases e
  have extended : ExtendsByGCI p o.axioms
      (o.axioms ++ (List.finRange s.proxies).map (fun i => Ax.sub (o.body i) (.proxy i)) ++
        fs.filterMap Fact.toAx) := by
    constructor
    · intro k hk; simp [hk]
    · intro k hk
      simp only [List.mem_append,List.mem_map] at hk
      rcases hk with (h|⟨i,_,rfl⟩)|h
      · exact .inl h
      · exact .inr ⟨bd i,trivial⟩
      · exact .inr (law k h)
  cases t <;> simp [Trial.safeOver,asTrial,lhs,rhs,bd,safe_tag] <;> simpa only [List.append_assoc] using extended

private theorem denial_safe {p base} {t : Trial s} (h : t.safeOver p base) (e : Obs s) :
    (t.deny e.concept).safeOver p base :=
  ⟨h.1,h.2.1,fun _ hc => (List.mem_cons.mp hc).elim
    (fun eq => eq ▸ safe_obs p e) (h.2.2 _)⟩

private theorem ordinary_safe {p base} {t : Trial s} (h : t.safeOver p base) :
    ExtendsByGCI p (base.map (Ax.mapConcept Concept.shift)) t.ordinary := by
  constructor
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    have mem := h.1.1 a ha
    simp only [Trial.ordinary,List.mem_append,List.mem_cons]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  · intro k hk
    simp only [Trial.ordinary,List.mem_append,List.mem_cons,List.mem_map] at hk
    rcases hk with ((rfl|⟨a,ha,rfl⟩)|⟨c,hc,rfl⟩)|⟨c,hc,rfl⟩
    · exact .inr ⟨trivial,trivial⟩
    · rcases h.1.2 a ha with mem|extra
      · exact .inl (List.mem_map.mpr ⟨_,mem,rfl⟩)
      · exact .inr ((extra_shift ..).2 extra)
    · exact .inr ⟨trivial,(shift_safe ..).2 (h.2.1 c hc)⟩
    · exact .inr ⟨⟨trivial,(shift_safe ..).2 (h.2.2 c hc)⟩,trivial⟩

theorem profile_preservation (o : Source v) (p : Role → Prop)
    (valid : ∀ c ∈ o.expressions, c.safe p) (fs k q)
    (mem : q ∈ (requestsFor o.compile fs k).queries) :
    ExtendsByGCI p (o.compile.axioms.map (Ax.mapConcept Concept.shift)) q := by
  have body (i) : (o.compile.body i).safe p := by
    have h : definitionAt o.table i ∈ o.table := List.getElem_mem _
    obtain ⟨c,hc,hb⟩ := List.mem_flatMap.mp h
    exact flat_safe _ _ _ (filler_safe p c (valid c hc) hb)
  have base (t) := seed_safe o.compile fs t p body
    (flat_safe _ _ _ (valid _ (List.mem_cons_self ..)))
    (flat_safe _ _ _ (valid _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  cases k with
  | clash =>
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem; exact ordinary_safe (base t)
  | active t =>
    cases t with
    | root => contradiction
    | child i t =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      exact ordinary_safe (denial_safe (base u) (.existsGuard i t))
  | law k =>
    cases k with
    | eqName a b =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      exact ordinary_safe (denial_safe (base u) (.equal a b))
    | transfer i t r =>
      simp only [requestsFor,Condition.queries] at mem
      split at mem
      · simp only [List.mem_singleton] at mem
        subst q; exact ordinary_safe (denial_safe (base _) (.row r))
      · contradiction

end ModalEL
