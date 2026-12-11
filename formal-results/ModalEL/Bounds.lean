import ModalEL.Source

/-! Structural size counts each indexed symbol occurrence once. An EL query is
a list of axiom trees. Bounds on both its length and its largest tree bound the
total number of nodes. Long source identifiers need only a finite symbol table. -/
namespace ModalEL
variable {s : Sig} {v : Vocabulary}

def DR.nodes : DR s → Nat
  | .inter r t => r.nodes + t.nodes + 1 | _ => 1

def Concept.nodes : Concept s → Nat
  | .conj c e => c.nodes + e.nodes + 1 | .someR _ c => c.nodes + 2
  | .dataSome _ t => t.nodes + 2 | _ => 1

def Ax.nodes : Ax s → Nat
  | .sub c e => c.nodes + e.nodes + 1 | .chain rs _ => rs.length + 2
  | .equivRoles rs => rs.length + 1
  | .range _ c => c.nodes + 2 | .key c rs ds => c.nodes + rs.length + ds.length + 1
  | .drange _ t => t.nodes + 2 | _ => 3

def Expr.nodes : Expr v → Nat
  | .conj c e => c.nodes + e.nodes + 1 | .someR _ c => c.nodes + 2
  | .diamond c => c.nodes + 1 | .dataSome _ t => t.nodes + 2 | _ => 1

def Statement.nodes : Statement v → Nat
  | .sub c e => c.nodes + e.nodes + 1 | .chain rs _ => rs.length + 2
  | .equivRoles rs => rs.length + 1
  | .range _ c => c.nodes + 2 | .key c rs ds => c.nodes + rs.length + ds.length + 1
  | .drange _ t => t.nodes + 2 | _ => 3

def Source.nodes (o : Source v) :=
  o.lhs.nodes + o.rhs.nodes + (o.axioms.map Statement.nodes).sum + o.axioms.length + v.rigid + 1

theorem sum_member {xs : List α} (n : α → Nat) {x} (h : x ∈ xs) : n x ≤ (xs.map n).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h <;> simp only [List.map_cons,List.sum_cons]
    · omega
    · have := ih h; omega

theorem sum_bound {xs : List α} (n : α → Nat) {b} (h : ∀ x ∈ xs, n x ≤ b) :
    (xs.map n).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]; omega

private theorem lift_nodes {m} (t : DR (v.sig 0)) : (liftRange (m:=m) t).nodes = t.nodes := by
  induction t <;> simp_all [liftRange,DR.nodes]

theorem flat_nodes (tab : List (Expr v)) (c : Expr v) : (c.flat tab).nodes ≤ c.nodes := by
  induction c with
  | diamond c => simp only [Expr.flat]; split <;> simp [Concept.nodes,Expr.nodes]
  | _ => simp_all [Expr.flat,Concept.nodes,Expr.nodes,lift_nodes] <;> omega

theorem lower_nodes (tab : List (Expr v)) (k : Statement v) : (k.lower tab).nodes ≤ k.nodes := by
  cases k <;> simp [Statement.lower,Statement.nodes,Ax.nodes,lift_nodes]
  all_goals first | exact flat_nodes .. | apply Nat.add_le_add <;> apply flat_nodes

theorem filler_nodes (c : Expr v) {b} (h : b ∈ c.fillers) : b.nodes ≤ c.nodes := by
  induction c with
  | conj c e ih jh =>
    rcases List.mem_append.mp h with hc | he
    · have := ih hc; simp [Expr.nodes]; omega
    · have := jh he; simp [Expr.nodes]; omega
  | diamond c ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [Expr.nodes]
    · have := ih h; simp [Expr.nodes]; omega
  | someR _ c ih => have := ih h; simp [Expr.nodes]; omega
  | _ => contradiction

theorem filler_count (c : Expr v) : c.fillers.length ≤ c.nodes := by
  induction c <;> simp_all [Expr.fillers,Expr.nodes] <;> omega

private theorem class_sum (k : Statement v) : (k.classes.map Expr.nodes).sum ≤ k.nodes := by
  cases k <;> simp [Statement.classes,Statement.nodes] <;> omega

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem all_sum (ks : List (Statement v)) :
    ((ks.flatMap Statement.classes).map Expr.nodes).sum ≤ (ks.map Statement.nodes).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have := class_sum k
    simp [sumAppend]; omega

private theorem expr_sum (o : Source v) : (o.expressions.map Expr.nodes).sum ≤ o.nodes := by
  have h := all_sum o.axioms
  simp [Source.expressions,Source.nodes]; omega

theorem table_bound (o : Source v) : o.table.length ≤ o.nodes := by
  apply Nat.le_trans _ (expr_sum o)
  change (o.expressions.flatMap Expr.fillers).length ≤ _
  induction o.expressions with
  | nil => simp
  | cons c cs ih => have := filler_count c; simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]; omega

def Input.fits (o : Input s) (b : Nat) :=
  o.axioms.length ≤ b ∧ (∀ k ∈ o.axioms, k.nodes ≤ b) ∧
  (∀ i, (o.body i).nodes ≤ b) ∧ o.lhs.nodes ≤ b ∧ o.rhs.nodes ≤ b

theorem compiled_fits (o : Source v) : o.compile.fits o.nodes := by
  have ex (c) (h : c ∈ o.expressions) := Nat.le_trans (sum_member Expr.nodes h) (expr_sum o)
  refine ⟨?_,?_,?_,Nat.le_trans (flat_nodes ..) (ex _ (List.mem_cons_self ..)),
    Nat.le_trans (flat_nodes ..) (ex _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  · simp [Source.compile,Source.nodes]; omega
  · intro k hk
    change k ∈ o.axioms.map _ at hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have h := Nat.le_trans (lower_nodes o.table j) (sum_member Statement.nodes hj)
    unfold Source.nodes; omega
  · intro i
    have mem : definitionAt o.table i ∈ o.table := List.getElem_mem _
    obtain ⟨c,hc,hb⟩ := List.mem_flatMap.mp mem
    exact Nat.le_trans (flat_nodes ..) (Nat.le_trans (filler_nodes c hb) (ex c hc))

@[simp] theorem shift_nodes (c : Concept s) : c.shift.nodes = c.nodes := by
  induction c <;> simp_all [Concept.shift,Concept.nodes]
@[simp] theorem ax_shift_nodes (k : Ax s) : (k.mapConcept Concept.shift).nodes = k.nodes := by
  cases k <;> simp [Ax.mapConcept,Ax.nodes]

private theorem tag_nodes (t : Options s) : (tagC t).nodes = 1 := by cases t <;> rfl
private theorem row_nodes (r : Row s) : r.concept.nodes ≤ 5 := by
  cases r <;> simp [Row.concept,Obs.concept,Common.ax,Ax.nodes,Concept.nodes,atName,everywhereSome]
private theorem obs_nodes (q : Obs s) : q.concept.nodes ≤ 5 := by
  cases q with
  | existsGuard _ t => simp [Obs.concept,everywhereSome,guardC,Concept.nodes,tag_nodes]
  | equal => simp [Row.concept,Obs.concept,Common.ax,Ax.nodes,Concept.nodes,atName,everywhereSome]
  | row r => exact row_nodes r
private theorem common_nodes (k : Common s) : k.ax.nodes ≤ 9 := by
  cases k with
  | eqName => simp [Row.concept,Obs.concept,Common.ax,Ax.nodes,Concept.nodes,atName,everywhereSome]
  | transfer i t r =>
    have := row_nodes r
    simp [Common.ax,Ax.nodes,guardC,Concept.nodes,tag_nodes]; omega

def Trial.bounded (q : Trial s) (b slots : Nat) :=
  q.laws.length + q.yes.length + q.no.length ≤ slots ∧
  (∀ k ∈ q.laws, k.nodes ≤ b) ∧ (∀ c ∈ q.yes, c.nodes ≤ b) ∧
    (∀ c ∈ q.no, c.nodes ≤ b)

private theorem trial_bound (o : Input s) (fs : List (Fact s)) (t : Seed s) {b}
    (h : o.fits b) : (asTrial o fs t).bounded (b+9) (b+s.proxies+fs.length+2) := by
  obtain ⟨len,ax,body,lhs,rhs⟩ := h
  have common (k) (hk : k ∈ fs.filterMap Fact.toAx) : k.nodes ≤ b+9 := by
    obtain ⟨f,hf,eq⟩ := List.mem_filterMap.mp hk
    cases f with
    | law z => cases eq; have := common_nodes z; omega
    | clash | active => cases eq
  have up (i : Ix s) : (Ax.sub (o.body i) (.proxy i)).nodes ≤ b+9 := by
    have := body i; simp [Ax.nodes,Concept.nodes]; omega
  have fl := List.length_filterMap_le Fact.toAx fs
  cases t <;> simp only [Trial.bounded,asTrial,List.length_append,List.length_cons,
    List.length_nil,List.length_map,List.length_finRange,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,mem_indices,
    true_implies,tag_nodes] <;> exact
      ⟨by omega,⟨⟨fun k hk => Nat.le_trans (ax k hk) (by omega),up⟩,common⟩,
        by first | omega | constructor <;> first | apply Nat.le_trans (body _) <;> omega | omega,
        by first | omega | trivial⟩

private theorem deny_bound (q : Trial s) {b slots} (h : q.bounded (b+9) slots) (e : Obs s) :
    (q.deny e.concept).bounded (b+9) (slots+1) := by
  have he := obs_nodes e
  obtain ⟨n,law,yes,no⟩ := h
  exact ⟨by simp [Trial.deny]; omega,law,yes,by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · exact no _ hc⟩

private theorem ordinary_bound (q : Trial s) {b slots} (h : q.bounded b slots) :
    q.ordinary.length ≤ slots+1 ∧ ∀ k ∈ q.ordinary, k.nodes ≤ b+5 := by
  obtain ⟨len,law,yes,no⟩ := h
  constructor
  · simp [Trial.ordinary]; omega
  · intro k hk
    simp only [Trial.ordinary,List.mem_append,List.mem_cons,List.mem_map] at hk
    rcases hk with ((rfl | ⟨k,hk,rfl⟩) | ⟨c,hc,rfl⟩) | ⟨c,hc,rfl⟩
    · simp [Ax.nodes,Concept.nodes,everywhereSome]
    · have := law k hk; simp; omega
    · have := yes c hc; simp [Ax.nodes,Concept.nodes]; omega
    · have := no c hc; simp [Ax.nodes,Concept.nodes]; omega

def Condition.queries : Condition s → List (List (Ax s))
  | .always => [] | .batch qs => qs

theorem query_size (o : Input s) (fs k) {b} (h : o.fits b) (q)
    (hq : q ∈ (requestsFor o fs k).queries) :
    (q.map Ax.nodes).sum ≤ (b+s.proxies+fs.length+4)*(b+14) := by
  have bound (t) := trial_bound o fs t h
  have bare (t) := ordinary_bound _ (bound t)
  have denied (t) (e) := ordinary_bound _ (deny_bound _ (bound t) e)
  have finish (len : q.length ≤ b+s.proxies+fs.length+4) (each : ∀ x ∈ q, Ax.nodes x ≤ b+14) :=
    Nat.le_trans (sum_bound _ each) (Nat.mul_le_mul_right (b+14) len)
  cases k with
  | clash =>
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact finish (Nat.le_trans (bare t).1 (by omega)) (bare t).2
  | active t =>
    cases t with
    | root => contradiction
    | child i t =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
      exact finish (denied u (.existsGuard i t)).1 (denied u (.existsGuard i t)).2
  | law k =>
    cases k with
    | eqName a b =>
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
      exact finish (denied u (.equal a b)).1 (denied u (.equal a b)).2
    | transfer i t r =>
      simp only [requestsFor,Condition.queries] at hq
      split at hq
      · simp only [List.mem_singleton] at hq
        subst q
        exact finish (denied _ (.row r)).1 (denied _ (.row r)).2
      · contradiction

end ModalEL
