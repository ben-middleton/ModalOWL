import ModalEL.Finite

namespace ModalEL

/-- An explicit value space realizing the observable datatype information.
Finite indices are assigned after decoding literals and identifying equal values. -/
def canonicalMap (s : Sig) (literalTags : Lit s → Tag) : DataMap s where
  Val := Lit s ⊕ (Tag × Nat)
  tag v := match v with | .inl i => literalTags i | .inr (t,_) => t
  lit := .inl
  lit_inj := fun eq => Sum.inl.inj eq
  spare t n := .inr (t,n)
  spare_tag _ _ := rfl
  spare_inj := fun eq => congrArg Prod.snd (Sum.inr.inj eq)
  spare_fresh := fun _ _ _ eq => by cases eq

inductive Leaf (s : Sig) where
  | datatype (t : Tag) | literal (i : Lit s)
deriving DecidableEq

def Leaf.range : Leaf s → DR s
  | .datatype t => .base t | .literal i => .one i

def tags : List Tag :=
  [.all,.xml,.hex,.base64,.iri] ++ (List.finRange 5).map .num ++
  (List.finRange 7).map .str ++ (List.finRange 2).map .time

theorem mem_tags (t : Tag) : t ∈ tags := by cases t <;> simp [tags]
def leaves (s : Sig) := tags.map (Leaf.datatype (s:=s)) ++ (List.finRange s.literals).map Leaf.literal
theorem mem_leaves (k : Leaf s) : k ∈ leaves s := by cases k <;> simp [leaves,mem_tags]
theorem leaves_length (s : Sig) : (leaves s).length = 19+s.literals := by
  simp [leaves,tags]; omega

/-- Definition references index the tail of the list (their previously available
definitions). A well-formed OWL input admits this dependency order. -/
inductive RangeExpr (s : Sig) where
  | leaf (a : Leaf s) | ref (i : Nat) | inter (r t : RangeExpr s)

def RangeExpr.eval {d : DataMap s} (env : List (d.Val → Prop)) : RangeExpr s → d.Val → Prop
  | .leaf k, x => k.range.holds d x
  | .ref i, x => ((env[i]?).getD (fun _ => True)) x
  | .inter a b, x => a.eval env x ∧ b.eval env x

def RangeExpr.needs (env : List (List (Leaf s))) : RangeExpr s → Leaf s → Bool
  | .leaf k, t => k == t
  | .ref i, t => ((env[i]?).getD []).contains t
  | .inter a b, t => a.needs env t || b.needs env t

def RangeExpr.compact (e : RangeExpr s) (env : List (List (Leaf s))) : List (Leaf s) :=
  (leaves s).filter (e.needs env)

theorem compact_length (e : RangeExpr s) (env) : (e.compact env).length ≤ 19+s.literals := by
  rw [←leaves_length s]; exact List.length_filter_le ..

def leafPred (d : DataMap s) (ks : List (Leaf s)) (x : d.Val) : Prop := ∀ k ∈ ks, k.range.holds d x

private theorem ref_lookup (d : DataMap s) (env : List (List (Leaf s))) (i : Nat) (x : d.Val) :
    ((env.map (leafPred d))[i]?.getD (fun _ => True)) x ↔ leafPred d (env[i]?.getD []) x := by
  simp only [List.getElem?_map]
  cases env[i]? <;> simp [leafPred]

theorem compact_correct (d : DataMap s) (e : RangeExpr s) (env x) :
    leafPred d (e.compact env) x ↔ e.eval (env.map (leafPred d)) x := by
  have hp (t : RangeExpr s) : leafPred d (t.compact env) x ↔
      ∀ k, t.needs env k = true → k.range.holds d x := by simp [leafPred,RangeExpr.compact,mem_leaves]
  rw [hp]
  induction e with
  | leaf k => simp [RangeExpr.needs,RangeExpr.eval]
  | ref i => simpa only [RangeExpr.needs,List.contains_iff_mem,RangeExpr.eval,leafPred] using (ref_lookup d env i x).symm
  | inter a b ha hb =>
    simp only [RangeExpr.needs,Bool.or_eq_true,RangeExpr.eval,←ha,←hb,or_imp,forall_and]

def definitions (es : List (RangeExpr s)) : List (List (Leaf s)) :=
  match es with
  | [] => []
  | e::tail => let env := definitions tail; e.compact env :: env

def interpretations (d : DataMap s) : List (RangeExpr s) → List (d.Val → Prop)
  | [] => []
  | e::tail => let env := interpretations d tail; e.eval env :: env

theorem definitions_correct (d : DataMap s) (es : List (RangeExpr s)) :
    (definitions es).map (leafPred d) = interpretations d es := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    simp only [definitions,List.map_cons,interpretations,←ih]
    exact congrArg (fun h => h :: _) (funext fun x => propext (compact_correct d e _ x))

def intersectLeaves : List (Leaf s) → DR s
  | [] => .base .all | t::ts => .inter t.range (intersectLeaves ts)

theorem intersectLeaves_correct (d : DataMap s) (ts : List (Leaf s)) (x) :
    (intersectLeaves ts).holds d x ↔ leafPred d ts x := by
  induction ts with
  | nil => simp [intersectLeaves,DR.holds,Tag.inRange,leafPred]
  | cons t ts ih => simp [intersectLeaves,DR.holds,ih,leafPred]

theorem range_compile (d : DataMap s) (es : List (RangeExpr s)) (r : RangeExpr s) (x) :
    (intersectLeaves (r.compact (definitions es))).holds d x ↔ r.eval (interpretations d es) x := by
  rw [intersectLeaves_correct,compact_correct,definitions_correct]

end ModalEL
