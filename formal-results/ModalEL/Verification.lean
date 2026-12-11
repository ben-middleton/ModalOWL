import ModalEL.Bounds

namespace ModalEL
variable {s : Sig}

/-- Agreement for every fact list within the finite table budget, including
lists that a particular execution may never visit. -/
def CorrectOnQueries (d : DataMap s) (o : Input s) (oracle : List (Ax s) → Bool) :=
  ∀ fs : List (Fact s), fs.length ≤ factCount s → ∀ k q,
    q ∈ (requestsFor o fs k).queries → (oracle q = true ↔ Consistent d q)

private theorem eval_congr (c : Condition s) (f g : List (Ax s) → Bool)
    (h : ∀ q ∈ c.queries, f q = g q) : c.evaluate f = c.evaluate g := by
  cases c with
  | always => rfl
  | batch qs =>
    change ∀ q ∈ qs, _ at h
    simp [Condition.evaluate,List.map_congr_left h]

private theorem run_congr [DecidableEq α] (f g : List α → α → Bool × Nat) (n)
    (h : ∀ ks : List α, ks.length ≤ n → ∀ k, f ks k = g ks k)
    (fuel ks ts) (bound : ks.length + ts.length ≤ n) :
    run f fuel ks ts = run g fuel ks ts := by
  induction fuel generalizing ks ts with
  | zero => rfl
  | succ fuel ih =>
    have same : scan f ks ts = scan g ks ts := List.map_congr_left fun k _ =>
      congrArg (fun a => (k,a)) (h _ (by omega) k)
    simp only [run,same]
    split
    · rfl
    · rename_i e eq
      have mem := (scan_member_local (List.mem_of_find?_eq_some eq))
      have len := List.length_erase_of_mem mem
      have pos := List.length_pos_of_mem mem
      rw [ih (e.1::ks) (ts.erase e.1) (by simp only [List.length_cons]; omega)]
where
  scan_member_local {ks ts e} (he : e ∈ scan g ks ts) : e.1 ∈ ts := by
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp he
    exact h

theorem classifyPair_scoped (o : Input s) (d : DataMap s) {oracle}
    (ok : CorrectOnQueries d o oracle) :
    (classifyPair o oracle).1 = true ↔ ¬∃ f : Frame s d, Counter o f := by
  classical
  let spec := fun qs : List (Ax s) => decide (Consistent d qs)
  have corr : OrdinaryCorrect d spec := by intro qs; simp [spec]
  have eq := run_congr (fun fs k => (requestsFor o fs k).evaluate oracle)
    (fun fs k => (requestsFor o fs k).evaluate spec) (factCount s)
    (fun fs hn k => eval_congr _ _ _ (fun q hq => by
      have h := ok fs hn k q hq
      change oracle q = decide (Consistent d q)
      cases ho : oracle q <;> simp_all))
    (facts s).length [] (facts s) (by simp [facts_length])
  simpa only [classifyPair,eq] using classifyPair_correct o d corr

/-- Main source-level correctness theorem. Its only algorithmic parameter is an
ordinary consistency oracle on the explicitly generated instances. -/
theorem verification (o : Source v) (d : DataMap (Slots o.table)) {oracle}
    (ok : CorrectOnQueries d o.compile oracle) :
    (o.decideSubsumption oracle).1 = true ↔ ¬∃ f : Frame _ d, o.counter f :=
  (classifyPair_scoped o.compile d ok).trans (not_congr (o.counter_equiv d))

/-- A monotone polynomial envelope obtained by setting both the number
of possibility occurrences and the number of rigid names to the input size. -/
def scale (n : Nat) : Sig := ⟨n,0,0,n⟩

theorem source_bounds (o : Source v) :
    testCount (Slots o.table) ≤ testCount (scale o.nodes) ∧
    factCount (Slots o.table) ≤ factCount (scale o.nodes) := by
  let s := Slots o.table
  have hm : s.proxies ≤ o.nodes := table_bound o
  have hn : s.rigid ≤ o.nodes := by change v.rigid ≤ _; unfold Source.nodes; omega
  have hchild := Nat.mul_le_mul hm (Nat.add_le_add_left hn 1)
  have htest := Nat.add_le_add_left hchild 1
  have hrow := Nat.add_le_add (Nat.add_le_add hm hn) (Nat.mul_le_mul hm hn)
  exact ⟨htest,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left htest 1)
    (Nat.mul_le_mul hn hn)) (Nat.mul_le_mul hchild hrow)⟩

/-- Bounds for one pair, measured on the original unflattened syntax. -/
theorem resources (o : Source v) (oracle) :
    (o.decideSubsumption oracle).2 ≤ (factCount (scale o.nodes))^2 * testCount (scale o.nodes) ∧
    ∀ fs : List (Fact (Slots o.table)), fs.length ≤ factCount (Slots o.table) →
      ∀ k q, q ∈ (requestsFor o.compile fs k).queries →
        (q.map Ax.nodes).sum ≤ (2*o.nodes + factCount (scale o.nodes) + 4)*(o.nodes+14) := by
  obtain ⟨t,f⟩ := source_bounds o
  constructor
  · apply Nat.le_trans (classifyPair_calls o.compile oracle)
    simp only [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul f f) t
  · intro fs len k q mem
    apply Nat.le_trans (query_size o.compile fs k (compiled_fits o) q mem)
    apply Nat.mul_le_mul_right
    have hm := table_bound o
    change o.nodes + o.table.length + fs.length + 4 ≤ _
    omega

/-- One-world embedding for the lower-bound half. The reduction on a modal-free
normalized instance is the identity on all of its axioms and on its query. -/
theorem modalFree_conservative (o : Input s) (d : DataMap s) (empty : s.proxies = 0) :
    (∃ f : Frame s d, Counter o f) ↔
    ∃ p : Point s d, (∀ a ∈ o.axioms, a.holds p.loc) ∧
      o.lhs.holds p.loc p.pt ∧ ¬o.rhs.holds p.loc p.pt := by
  constructor
  · rintro ⟨f,h,_,w,x,yes,no⟩
    exact ⟨⟨f.loc w,x⟩,h w,yes,no⟩
  · rintro ⟨p,h,yes,no⟩
    let f : Frame s d := {
      World := Unit, nonempty := ⟨()⟩, Object := p.loc.Obj, loc := fun _ => p.loc
      inhabited := fun _ => ⟨p.pt⟩, place := fun _ x => x
      inj := fun _ {_ _} h => h, rigid := fun _ _ _ => rfl
      acc := fun _ _ => True, refl := fun _ => trivial, trans := fun _ _ => trivial }
    exact ⟨f,fun _ => h,fun _ i => False.elim (by have := i.isLt; omega),
      ⟨(),p.pt,yes,no⟩⟩

/-- Classify a supplied finite signature. Source axioms and their proxy
definitions are shared across the pair tests. -/
def hierarchy (o : Input s) (ids : List Nat) (oracle : List (Ax s) → Bool) : List (Nat × Nat) :=
  (cross ids ids Prod.mk).filter fun (a,b) =>
    (classifyPair {o with lhs := .atom a, rhs := .atom b} oracle).1

theorem hierarchy_correct (o : Input s) (ids : List Nat) (d : DataMap s) {oracle}
    (ok : ∀ a ∈ ids, ∀ b ∈ ids, CorrectOnQueries d {o with lhs := .atom a, rhs := .atom b} oracle)
    (a b) : (a,b) ∈ hierarchy o ids oracle ↔ a ∈ ids ∧ b ∈ ids ∧
      ¬∃ f : Frame s d, Counter {o with lhs := .atom a, rhs := .atom b} f := by
  simp only [hierarchy,List.mem_filter,mem_cross,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,ha,_,hb,rfl,rfl⟩,yes⟩
    exact ⟨ha,hb,(classifyPair_scoped _ d (ok _ ha _ hb)).1 yes⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨a,ha,b,hb,rfl,rfl⟩,(classifyPair_scoped _ d (ok a ha b hb)).2 h⟩

/-- Sum the instrumented costs of the same pair tests used by `hierarchy`. -/
def hierarchyCalls (o : Input s) (ids : List Nat) (oracle : List (Ax s) → Bool) :=
  ((cross ids ids Prod.mk).map fun (a,b) =>
    (classifyPair {o with lhs := .atom a, rhs := .atom b} oracle).2).sum

theorem hierarchy_calls_bound (o : Input s) (ids oracle) :
    hierarchyCalls o ids oracle ≤ ids.length^2 * ((factCount s)^2 * testCount s) := by
  unfold hierarchyCalls
  rw [Nat.pow_two ids.length,←length_cross ids ids Prod.mk]
  apply sum_bound
  intro pair _
  exact classifyPair_calls _ _

end ModalEL
