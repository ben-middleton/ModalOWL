import Std

/-! Typed local interpretations. Object domains may differ between worlds.
Literal indices denote distinct decoded values, so equal lexical denotations share an index. -/
namespace ModalEL

/-- Exact primitive datatype memberships from the paper, ordered narrowest first.
Numeric levels are nonNegativeInteger, integer, decimal, rational, real.
String levels are NCName, Name, NMTOKEN, token, normalizedString, string,
PlainLiteral. Time levels are dateTimeStamp, dateTime. As a value tag, `all`
means membership only in rdfs:Literal among the supported primitives. -/
inductive Tag where
  | all | num (level : Fin 5) | str (level : Fin 7) | time (level : Fin 2)
  | xml | hex | base64 | iri
deriving DecidableEq

def Tag.inRange (v r : Tag) : Prop :=
  match r, v with
  | .all, _ => True
  | .num j, .num i => i ≤ j
  | .str j, .str i => i ≤ j
  | .time j, .time i => i ≤ j
  | .xml, .xml | .hex, .hex | .base64, .base64 | .iri, .iri => True
  | _, _ => False

private def maxLevel {n} (i j : Fin n) : Fin n := ⟨max i.val j.val, by omega⟩

def Tag.common : Tag → Tag → Tag
  | .num i, .num j => .num (maxLevel i j)
  | .str i, .str j => .str (maxLevel i j)
  | .time i, .time j => .time (maxLevel i j)
  | .xml, .xml => .xml | .hex, .hex => .hex
  | .base64, .base64 => .base64 | .iri, .iri => .iri
  | _, _ => .all

theorem Tag.common_spec (a b t : Tag) :
    (a.common b).inRange t ↔ a.inRange t ∧ b.inRange t := by
  cases t <;> cases a <;> cases b <;> simp [common, inRange, maxLevel, Fin.le_def, Nat.max_le] <;> omega

/-- The finite vocabulary of a decoded input. Only rigid individual names index
successor tests. Flexible names remain available in ordinary local expressions. -/
structure Sig where
  rigid : Nat
  flexible : Nat
  literals : Nat
  proxies : Nat

abbrev Rig (s : Sig) := Fin s.rigid
abbrev Name (s : Sig) := Sum (Rig s) (Fin s.flexible)
abbrev Lit (s : Sig) := Fin s.literals
abbrev Ix (s : Sig) := Fin s.proxies

structure DataMap (s : Sig) where
  Val : Type
  tag : Val → Tag
  lit : Lit s → Val
  lit_inj : ∀ {i j}, lit i = lit j → i = j
  /-- Each exact type has infinitely many values outside the finite input literals. -/
  spare : Tag → Nat → Val
  spare_tag : ∀ t n, tag (spare t n) = t
  spare_inj : ∀ {t u m n}, spare t m = spare u n → m = n
  spare_fresh : ∀ t n i, spare t n ≠ lit i

inductive DR (s : Sig) where
  | base (t : Tag) | one (i : Lit s) | inter (a b : DR s)
deriving DecidableEq

def DR.holds {s} (d : DataMap s) : DR s → d.Val → Prop
  | .base t, v => (d.tag v).inRange t
  | .one i, v => v = d.lit i
  | .inter a b, v => a.holds d v ∧ b.holds d v

inductive Role where | named (id : Nat) | top | bot
deriving DecidableEq

/-- The top data property is allowed only as a superproperty, a tautology
removed in normalization. Bottom is allowed everywhere. -/
inductive DRole where | named (id : Nat) | bot
deriving DecidableEq

structure Local (s : Sig) (d : DataMap s) where
  Obj : Type
  name : Name s → Obj
  named : Obj → Prop
  named_ok : ∀ a, named (name a)
  atom : Nat → Obj → Prop
  op : Nat → Obj → Obj → Prop
  dp : Nat → Obj → d.Val → Prop
  proxy : Ix s → Obj → Prop

def Local.rel {s d} (l : Local s d) : Role → l.Obj → l.Obj → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .named r, x, y => l.op r x y

def Local.dataRel {s d} (l : Local s d) : DRole → l.Obj → d.Val → Prop
  | .bot, _, _ => False
  | .named r, x, v => l.dp r x v

inductive Concept (s : Sig) where
  | top | bot | atom (i : Nat) | proxy (i : Ix s) | nom (a : Name s)
  | conj (a b : Concept s) | someR (r : Role) (c : Concept s) | self (r : Role)
  | dataSome (r : DRole) (t : DR s)
deriving DecidableEq

def Concept.holds {s d} (l : Local s d) : Concept s → l.Obj → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom i, x => l.atom i x
  | .proxy i, x => l.proxy i x
  | .nom a, x => x = l.name a
  | .conj a b, x => a.holds l x ∧ b.holds l x
  | .someR r c, x => ∃ y, l.rel r x y ∧ c.holds l y
  | .self r, x => l.rel r x x
  | .dataSome r t, x => ∃ v, l.dataRel r x v ∧ t.holds d v

def walk {O : Type} (r : Role → O → O → Prop) : List Role → O → O → Prop
  | [], x, y => x = y
  | k :: ks, x, y => ∃ z, r k x z ∧ walk r ks z y

/-- Normalized ordinary axiom shapes. Class equivalences split into inclusions, disjointness uses bottom, and assertions use singleton classes.
Data and object has-value are existential restrictions with singleton fillers. -/
inductive Ax (s : Sig) where
  | sub (c e : Concept s)
  | chain (rs : List Role) (r : Role)
  | equivRoles (rs : List Role)
  | range (r : Role) (c : Concept s)
  | dsub (r q : DRole)
  | drange (r : DRole) (t : DR s)
  | functional (r : DRole)
  | key (c : Concept s) (rs : List Role) (ds : List DRole)

def Ax.holds {s d} (l : Local s d) : Ax s → Prop
  | .sub c e => ∀ x, c.holds l x → e.holds l x
  | .chain rs r => ∀ x y, walk l.rel rs x y → l.rel r x y
  | .equivRoles rs => ∀ a ∈ rs, ∀ b ∈ rs, ∀ x y, l.rel a x y → l.rel b x y
  | .range r c => ∀ x y, l.rel r x y → c.holds l y
  | .dsub r q => ∀ x v, l.dataRel r x v → l.dataRel q x v
  | .drange r t => ∀ x v, l.dataRel r x v → t.holds d v
  | .functional r => ∀ x v u, l.dataRel r x v → l.dataRel r x u → v = u
  | .key c rs ds => ∀ x y, c.holds l x → c.holds l y → l.named x → l.named y →
      (∀ r ∈ rs, ∃ z, l.named z ∧ l.rel r x z ∧ l.rel r y z) →
      (∀ r ∈ ds, ∃ v, l.dataRel r x v ∧ l.dataRel r y v) → x = y

structure Input (s : Sig) where
  axioms : List (Ax s)
  body : Ix s → Concept s
  lhs : Concept s
  rhs : Concept s

/-- A global object is represented at a world by its unique local preimage.
Injective placements are equivalent to identifying each fiber with its image. -/
structure Frame (s : Sig) (d : DataMap s) where
  World : Type
  nonempty : Nonempty World
  Object : Type
  loc : World → Local s d
  inhabited : ∀ w, Nonempty (loc w).Obj
  place : (w : World) → (loc w).Obj → Object
  inj : ∀ w {x y}, place w x = place w y → x = y
  rigid : ∀ w v a, place w ((loc w).name (.inl a)) = place v ((loc v).name (.inl a))
  acc : World → World → Prop
  refl : ∀ w, acc w w
  trans : ∀ {w v u}, acc w v → acc v u → acc w u

def Frame.poss {s d} (f : Frame s d) (c : (w : f.World) → (f.loc w).Obj → Prop)
    (w : f.World) (x : (f.loc w).Obj) : Prop :=
  ∃ v, f.acc w v ∧ ∃ y, f.place w x = f.place v y ∧ c v y

theorem Frame.poss_refl {s d} (f : Frame s d) (c : (w : f.World) → (f.loc w).Obj → Prop)
    (w x) (h : c w x) : f.poss c w x :=
  ⟨w, f.refl w, x, rfl, h⟩

/-- The witness for a nested possibility need not exist in any other world. -/
theorem Frame.poss_idem {s d} (f : Frame s d) (c : (w : f.World) → (f.loc w).Obj → Prop)
    (w x) : f.poss (f.poss c) w x ↔ f.poss c w x := by
  constructor
  · rintro ⟨v, wv, y, xy, u, vu, z, yz, hz⟩
    exact ⟨u, f.trans wv vu, z, xy.trans yz, hz⟩
  · exact f.poss_refl (f.poss c) w x

theorem Frame.poss_nom {s d} (f : Frame s d) (a : Rig s) (w) (x) :
    f.poss (fun v y => y = (f.loc v).name (.inl a)) w x ↔
      x = (f.loc w).name (.inl a) := by
  constructor
  · rintro ⟨v, _, _, h, rfl⟩
    exact f.inj w (h.trans (f.rigid v w a))
  · rintro rfl
    exact ⟨w, f.refl w, _, rfl, rfl⟩

def Counter {s d} (o : Input s) (f : Frame s d) : Prop :=
  (∀ w a, a ∈ o.axioms → a.holds (f.loc w)) ∧
  (∀ w i x, (f.loc w).proxy i x ↔ f.poss (fun v y => (o.body i).holds (f.loc v) y) w x) ∧
  ∃ w x, o.lhs.holds (f.loc w) x ∧ ¬o.rhs.holds (f.loc w) x

end ModalEL
