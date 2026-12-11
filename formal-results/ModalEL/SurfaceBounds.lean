import ModalEL.Normalization

namespace ModalEL
variable {v : Vocabulary}

def OWLAxiom.nodes : OWLAxiom v → Nat
  | .core k => k.nodes + 1
  | .equivalentClasses cs | .disjointClasses cs => (cs.map Expr.nodes).sum + cs.length + 1
  | .classMember _ c | .objectDomain _ c | .dataDomain _ c => c.nodes + 3
  | .equivalentDataProperties rs => rs.length + 1
  | .sameIndividuals ns | .differentIndividuals ns => ns.length + 1
  | _ => 5

def OWLSource.nodes (o : OWLSource v) :=
  o.lhs.nodes + o.rhs.nodes + (o.axioms.map OWLAxiom.nodes).sum + o.axioms.length + v.rigid + 1

private theorem positionPairs_length (xs : List α) : (positionPairs xs).length ≤ xs.length^2 := by
  induction xs with
  | nil => simp [positionPairs]
  | cons x xs ih =>
    simp only [positionPairs,List.length_append,List.length_map,List.length_cons,Nat.pow_two,
      Nat.succ_mul,Nat.mul_succ] at *
    omega

private theorem pair_members {xs : List α} {a b} (h : (a,b) ∈ positionPairs xs) :
    a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

private theorem count_pairs (xs : List α) (n) (h : xs.length ≤ n) :
    2*(positionPairs xs).length ≤ 2*(n+1)^2 := by
  have a := positionPairs_length xs
  exact Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.pow_le_pow_left (Nat.le_succ_of_le h) _))

theorem normalize_length (a : OWLAxiom v) :
    a.normalize.length ≤ 2*(a.nodes+1)^2 := by
  have twoSum {α : Type} (xs : List α) : (xs.map fun _ => 2).sum = 2*xs.length := by
    induction xs <;> simp_all <;> omega
  have single (n : Nat) : 1 ≤ 2*(n+1)^2 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.zero_lt_succ _))
  have onePair {α : Type} (xs : List α) (n) (h : xs.length ≤ n) :
      (positionPairs xs).length ≤ 2*(n+1)^2 := Nat.le_trans (by omega) (count_pairs xs n h)
  cases a <;> simp [OWLAxiom.normalize,OWLAxiom.nodes,twoSum]
  all_goals first
    | apply count_pairs; omega
    | apply onePair; omega
    | apply single

theorem normalize_nodes (a : OWLAxiom v) {k} (h : k ∈ a.normalize) : k.nodes ≤ 2*a.nodes+12 := by
  cases a <;> simp only [OWLAxiom.normalize,List.mem_flatMap,List.mem_map,List.mem_cons,
    List.not_mem_nil,or_false] at h
  all_goals first
    | contradiction
    | (subst k; simp [OWLAxiom.nodes,Statement.nodes,Expr.nodes,DR.nodes,hasDataValue,
        hasObjectValue,classAssertion,forbidAssertion] <;> omega)
    | skip
  all_goals obtain ⟨⟨a,b⟩,ab,hk⟩ := h
  all_goals have ⟨ha,hb⟩ := pair_members ab
  all_goals first
    | subst k
    | rcases hk with h|h <;> subst k
  all_goals simp only [OWLAxiom.nodes,Statement.nodes,Expr.nodes,classAssertion,forbidAssertion,Prod.fst,Prod.snd]
  all_goals first | omega | have := sum_member Expr.nodes ha; have := sum_member Expr.nodes hb; omega

/-- A polynomial envelope for the size after expanding n-ary surface axioms.
Each of at most n axioms produces at most 2(n+1)² normalized statements. -/
def normalizedBudget (n : Nat) := n + (n*(2*(n+1)^2))*(2*n+13)

theorem normalize_size (o : OWLSource v) : o.normalize.nodes ≤ normalizedBudget o.nodes := by
  let n := o.nodes
  have inputCount : o.axioms.length ≤ n := by dsimp [n,OWLSource.nodes]; omega
  have costs (a) (h : a ∈ o.axioms) : a.nodes ≤ n := by
    have := sum_member OWLAxiom.nodes h; dsimp [n,OWLSource.nodes]; omega
  have len : o.normalize.axioms.length ≤ n*(2*(n+1)^2) := by
    change (o.axioms.flatMap OWLAxiom.normalize).length ≤ _
    rw [List.length_flatMap]
    simp only [List.map_map]
    apply Nat.le_trans (sum_bound (fun (a : OWLAxiom v) => a.normalize.length) ?_) (Nat.mul_le_mul_right _ inputCount)
    intro a ha
    have le := Nat.add_le_add_right (costs a ha) 1
    exact Nat.le_trans (normalize_length a) (Nat.mul_le_mul_left 2 (by
      simpa [Nat.pow_two] using Nat.mul_le_mul le le))
  have total := sum_bound (xs:=o.normalize.axioms) Statement.nodes (b:=2*n+12) (by
    intro k hk
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
    have := normalize_nodes a hk
    have := costs a ha
    omega)
  have axSize : (o.normalize.axioms.map Statement.nodes).sum + o.normalize.axioms.length ≤
      n*(2*(n+1)^2)*(2*n+13) := by
    have sz := Nat.mul_le_mul_right (2*n+12) len
    rw [show 2*n+13 = (2*n+12)+1 from rfl,Nat.mul_succ]
    omega
  have outer : o.normalize.lhs.nodes + o.normalize.rhs.nodes + v.rigid + 1 ≤ n := by
    dsimp [n,OWLSource.nodes,OWLSource.normalize]; omega
  change o.normalize.lhs.nodes + o.normalize.rhs.nodes + _ + _ + v.rigid + 1 ≤
    n + n*(2*(n+1)^2)*(2*n+13)
  omega

end ModalEL
