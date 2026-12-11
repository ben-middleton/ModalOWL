import ModalEL.Materialization

namespace ModalEL
variable {s : Sig}

/-- A batch succeeds if any ordinary instance in it is inconsistent. -/
inductive Condition (s : Sig) where
  | always | batch (qs : List (List (Ax s)))

def Condition.evaluate (oracle : List (Ax s) → Bool) : Condition s → Bool × Nat
  | .always => (true,0)
  | .batch qs => ((qs.map oracle).contains false,qs.length)

def activeSeeds (fs : List (Fact s)) :=
  (seeds s).filter (fun u => fs.contains (.active u))

@[simp] theorem activeSeeds_mem (fs : List (Fact s)) (t : Seed s) :
    t ∈ activeSeeds fs ↔ .active t ∈ fs := by simp [activeSeeds]

def requestsFor (o : Input s) (fs : List (Fact s)) : Fact s → Condition s
  | .active .root => .always
  | .active (.child i t) => .batch ((activeSeeds fs).map fun u =>
      ((asTrial o fs u).deny (Obs.existsGuard i t).concept).ordinary)
  | .law (.eqName a b) => .batch ((activeSeeds fs).map fun u =>
      ((asTrial o fs u).deny (Obs.equal a b).concept).ordinary)
  | .law (.transfer i t r) =>
      .batch (if .active (.child i t) ∈ fs then
        [((asTrial o fs (.child i t)).deny (Obs.row r).concept).ordinary] else [])
  | .clash => .batch ((activeSeeds fs).map fun u => (asTrial o fs u).ordinary)

def OrdinaryCorrect (d : DataMap s) (oracle : List (Ax s) → Bool) :=
  ∀ as, oracle as = true ↔ Consistent d as

private theorem batch_true (d : DataMap s) {oracle} (ok : OrdinaryCorrect d oracle) (qs) :
    (Condition.evaluate oracle (.batch qs)).1 = true ↔ ∃ q ∈ qs, ¬Consistent d q := by
  simp only [Condition.evaluate,List.contains_iff_mem,List.mem_map]
  apply exists_congr; intro q
  rw [←ok q]; cases oracle q <;> simp

private theorem exists_map (xs : List α) (f : α → β) (p : β → Prop) :
    (∃ q ∈ xs.map f, p q) ↔ ∃ x ∈ xs, p (f x) := by
  constructor
  · rintro ⟨q,h,hp⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx,hp⟩
  · rintro ⟨x,hx,hp⟩; exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,hp⟩

theorem decision_rule (d : DataMap s) {oracle} (ok : OrdinaryCorrect d oracle)
    (o : Input s) (fs) (k) :
    ((requestsFor o fs k).evaluate oracle).1 = true ↔ Derivable d o fs k := by
  classical
  have inc (t) : ¬Consistent d (asTrial o fs t).ordinary ↔ ¬∃ p : Point s d, Test o fs t p := by
    simp only [ordinary_spec,asTrial_spec]
  have ent (t) (q : Obs s) :
      ¬Consistent d ((asTrial o fs t).deny q.concept).ordinary ↔ Implies d o fs t q := by
    simp [ordinary_spec,deny_spec,asTrial_spec,obs_spec,Implies]
  cases k with
  | clash => simp only [requestsFor,batch_true d ok,exists_map,activeSeeds_mem,inc,Derivable]
  | active t => cases t with
    | root => simp [requestsFor,Condition.evaluate,Derivable]
    | child => simp only [requestsFor,batch_true d ok,exists_map,activeSeeds_mem,ent,Derivable]
  | law k =>
    cases k with
    | eqName => simp only [requestsFor,batch_true d ok,exists_map,activeSeeds_mem,ent,Derivable]
    | transfer i t r =>
      by_cases h : Fact.active (.child i t) ∈ fs <;> simp [requestsFor,batch_true d ok,ent,Derivable,h]

theorem rule_cost (o : Input s) (fs k) (oracle) :
    ((requestsFor o fs k).evaluate oracle).2 ≤ testCount s := by
  have len : (activeSeeds fs).length ≤ testCount s :=
    (seeds_length s) ▸ List.length_filter_le _ _
  have pos : 1 ≤ testCount s := by simp [testCount]
  cases k with
  | clash => simpa [requestsFor,Condition.evaluate] using len
  | active t =>
    cases t <;> simp [requestsFor,Condition.evaluate,len]
  | law k =>
    cases k with
    | eqName => simpa [requestsFor,Condition.evaluate] using len
    | transfer i t r => by_cases h : Fact.active (.child i t) ∈ fs <;>
                         simp [requestsFor,Condition.evaluate,h,pos]

/-- The second result instruments the number of ordinary oracle calls.
The scan computes a row once per still unrecorded fact. -/
def scan (inspect : List α → α → Bool × Nat) (known todo : List α) :=
  todo.map fun a => (a,inspect known a)

def run [DecidableEq α] (inspect : List α → α → Bool × Nat) :
    Nat → List α → List α → List α × Nat
  | 0, known, _ => (known,0)
  | fuel+1, known, todo =>
    let rs := scan inspect known todo
    let cost := (rs.map fun e => e.2.2).sum
    match rs.find? (fun e => e.2.1) with
    | none => (known,cost)
    | some e =>
      let next := run inspect fuel (e.1 :: known) (todo.erase e.1)
      (next.1, cost + next.2)

private theorem scan_member {inspect : List α → α → Bool × Nat} {ks ts e}
    (h : e ∈ scan inspect ks ts) : e.1 ∈ ts ∧ e.2 = inspect ks e.1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨ha,rfl⟩

theorem run_complete [DecidableEq α] (inspect : List α → α → Bool × Nat)
    (I : List α → Prop) (add : ∀ ks k, I ks → (inspect ks k).1 = true → I (k::ks))
    (fuel ks ts) (room : ts.length ≤ fuel) (cover : ∀ a, a ∈ ks ∨ a ∈ ts) (good : I ks) :
    let final := (run inspect fuel ks ts).1
    I final ∧ ∀ a, (inspect final a).1 = true → a ∈ final := by
  induction fuel generalizing ks ts with
  | zero =>
    have empty : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    exact ⟨good,fun a _ => (cover a).resolve_right (by simp)⟩
  | succ n ih =>
    simp only [run]
    split
    · rename_i eq
      refine ⟨good,?_⟩
      intro a ha
      rcases cover a with hk | ht
      · exact hk
      · have me : (a,inspect ks a) ∈ scan inspect ks ts := List.mem_map.mpr ⟨a,ht,rfl⟩
        exact False.elim ((List.find?_eq_none.mp eq _ me) ha)
    · rename_i e h
      have ⟨mem, spec⟩ := scan_member (List.mem_of_find?_eq_some h)
      have yes := List.find?_some h
      have cover' (a) : a ∈ e.1 :: ks ∨ a ∈ ts.erase e.1 := by
        by_cases he : a = e.1
        · simp [he]
        · rcases cover a with hk | ht
          · exact Or.inl (List.mem_cons_of_mem _ hk)
          · exact Or.inr ((List.mem_erase_of_ne he).2 ht)
      have len := List.length_erase_of_mem mem
      exact ih _ _ (by omega) cover' (add _ _ good (spec ▸ yes))

theorem run_cost [DecidableEq α] (inspect : List α → α → Bool × Nat) (b : Nat)
    (hb : ∀ ks k, (inspect ks k).2 ≤ b) (fuel ks ts) :
    (run inspect fuel ks ts).2 ≤ fuel * (ts.length * b) := by
  have scanCost (xs : List α) (known) :
      ((scan inspect known xs).map fun e => e.2.2).sum ≤ xs.length*b := by
    induction xs with
    | nil => simp [scan]
    | cons a xs ih =>
      simp only [scan,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      have := hb known a
      omega
  induction fuel generalizing ks ts with
  | zero => simp [run]
  | succ n ih =>
    have budget := scanCost ts ks
    simp only [run,Nat.succ_mul]
    split
    · omega
    · rename_i e h
      have mem := (scan_member (List.mem_of_find?_eq_some h)).1
      have le : (ts.erase e.1).length ≤ ts.length := by rw [List.length_erase_of_mem mem]; omega
      have bound := Nat.mul_le_mul_left n (Nat.mul_le_mul_right b le)
      have rec := ih (e.1::ks) (ts.erase e.1)
      omega

def classifyPair (o : Input s) (oracle : List (Ax s) → Bool) : Bool × Nat :=
  let result := run (fun fs k => (requestsFor o fs k).evaluate oracle) (facts s).length [] (facts s)
  (result.1.contains .clash,result.2)

theorem classifyPair_correct (o : Input s) (d : DataMap s) {oracle} (ok : OrdinaryCorrect d oracle) :
    (classifyPair o oracle).1 = true ↔ ¬∃ f : Frame s d, Counter o f := by
  classical
  let inspect := fun fs k => (requestsFor o fs k).evaluate oracle
  let fs := (run inspect (facts s).length [] (facts s)).1
  have result := run_complete inspect (fun ks => ∀ f : Frame s d, Counter o f → Invariant o f ks)
    (fun ks k good en f hc => invariant_add hc (good f hc) ((decision_rule d ok o ks k).1 en))
    _ [] (facts s) (Nat.le_refl _) (fun a => Or.inr (mem_facts a)) (fun f _ => invariant_nil o f)
  have closed : Closed d o fs := fun k h => result.2 k ((decision_rule d ok o fs k).2 h)
  have h := closed_iff_counter o fs closed result.1
  change fs.contains .clash = true ↔ _
  rw [List.contains_iff_mem,←h]; simp

theorem classifyPair_calls (o : Input s) (oracle : List (Ax s) → Bool) :
    (classifyPair o oracle).2 ≤ (factCount s)^2 * testCount s := by
  have h := run_cost (fun fs k => (requestsFor o fs k).evaluate oracle) (testCount s)
    (fun ks k => rule_cost o ks k oracle) (facts s).length [] (facts s)
  simpa [classifyPair,facts_length,Nat.pow_two,Nat.mul_assoc] using h

end ModalEL
