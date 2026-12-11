import ModalEL.Queries

namespace ModalEL
def cross (xs : List α) (ys : List β) (f : α → β → γ) :=
  xs.flatMap fun x => ys.map (f x)

@[simp] theorem mem_cross {xs : List α} {ys : List β} {f : α → β → γ} {z : γ} :
    z ∈ cross xs ys f ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by simp [cross]

@[simp] theorem length_cross (xs : List α) (ys : List β) (f : α → β → γ) :
    (cross xs ys f).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih => simp [cross, Nat.succ_mul] at *; omega

def options (s : Sig) : List (Options s) := none :: (List.finRange s.rigid).map some
def children (s : Sig) := cross (List.finRange s.proxies) (options s) (fun i t => (i,t))
def seeds (s : Sig) : List (Seed s) := .root :: (children s).map (fun (i,t) => .child i t)
def rows (s : Sig) : List (Row s) :=
  (List.finRange s.proxies).map .pointProxy ++ (List.finRange s.rigid).map .pointEq ++
    cross (List.finRange s.proxies) (List.finRange s.rigid) .nameProxy
def namePairs (s : Sig) := cross (List.finRange s.rigid) (List.finRange s.rigid) Prod.mk
def observations (s : Sig) : List (Obs s) :=
  (children s).map (fun (i,t) => .existsGuard i t) ++
  (namePairs s).map (fun (a,b) => .equal a b) ++ (rows s).map .row
def facts (s : Sig) : List (Fact s) :=
  .clash :: ((seeds s).map .active ++ (namePairs s).map (fun (a,b) => .law (.eqName a b)) ++
    cross (children s) (rows s) (fun (i,t) r => .law (.transfer i t r)))

@[simp] theorem mem_options {s} (t : Options s) : t ∈ options s := by cases t <;> simp [options]
@[simp] theorem mem_children {s} (p : Ix s × Options s) : p ∈ children s := by
  cases p; simp [children]
@[simp] theorem mem_seeds {s} (t : Seed s) : t ∈ seeds s := by
  cases t <;> simp [seeds]
@[simp] theorem mem_rows {s} (r : Row s) : r ∈ rows s := by cases r <;> simp [rows]
@[simp] theorem mem_namePairs {s} (p : Rig s × Rig s) : p ∈ namePairs s := by cases p; simp [namePairs]
@[simp] theorem mem_obs {s} (q : Obs s) : q ∈ observations s := by cases q <;> simp [observations]
@[simp] theorem mem_facts {s} (k : Fact s) : k ∈ facts s := by
  cases k with
  | law k => cases k <;> simp [facts]
  | active t => simp [facts]
  | clash => simp [facts]

def testCount (s : Sig) := 1 + s.proxies * (1+s.rigid)
def rowCount (s : Sig) := s.proxies + s.rigid + s.proxies * s.rigid
def factCount (s : Sig) :=
  1 + testCount s + s.rigid*s.rigid + s.proxies*(1+s.rigid)*rowCount s

theorem seeds_length (s : Sig) : (seeds s).length = testCount s := by
  simp [seeds,children,options,testCount,Nat.add_comm]
theorem facts_length (s : Sig) : (facts s).length = factCount s := by
  simp only [facts,List.length_cons,List.length_append,List.length_map,length_cross,seeds_length,
    namePairs,children,options,rows,List.length_finRange,factCount,rowCount]
  simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end ModalEL
