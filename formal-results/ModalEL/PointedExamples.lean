import ModalEL.PointedOWL

/-! Two readings of the same assertion and a successor with a larger domain. -/
namespace ModalEL.Pointed.Examples

def vocab : Vocabulary := ⟨1,0,0⟩
private def p : Fin vocab.rigid := ⟨0,by decide⟩
private def person : Expr vocab := .atom 0
private def building : Expr vocab := .atom 1
private def singleton : Expr vocab := .nom (.inl p)
def laws : List (Statement vocab) :=
  [.sub (.conj person building) .bot,.sub person (.diamond building)]
def actual : List (Assertion vocab) := [⟨p,person⟩]

private def domain (w : Bool) := {x : Bool // x = false ∨ w = true}
private def fixed (w : Bool) : domain w := ⟨false,Or.inl rfl⟩

/-- At the root p is a person. At its proper successor p is a building
    and a second, unnamed object exists. -/
def worlds {m} (d : DataMap (vocab.sig m)) : Frame _ d where
  World := Bool
  nonempty := ⟨false⟩
  Object := Bool
  loc w := {
    Obj := domain w, name := fun _ => fixed w, named := fun x => x.val = false,
    named_ok := fun _ => rfl, atom := fun i x =>
      x.val = false ∧ ((i = 0 ∧ w = false) ∨ (i = 1 ∧ w = true)),
    op := fun _ _ _ => False, dp := fun _ _ _ => False, proxy := fun _ _ => False }
  inhabited w := ⟨fixed w⟩
  place _ x := x.val
  inj _ := Subtype.ext
  rigid _ _ _ := rfl
  acc w u := w = false ∨ w = u
  refl _ := Or.inr rfl
  trans := by rintro w u t (root|rfl) h; exact .inl root; exact h

variable {m : Nat} (d : DataMap (vocab.sig m))

theorem actual_model : Models laws actual (worlds d) false := by
  constructor
  · intro u _ k hk
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · cases u <;> simp [Statement.trueAt,Expr.eval,person,building,worlds]
    · intro x hx
      exact ⟨true,by cases u <;> simp [worlds],fixed true,hx.1,rfl,Or.inr ⟨rfl,rfl⟩⟩
  · simp [Actual,actual,Expr.eval,person,worlds,fixed]

theorem necessary_impossible :
    ¬∃ f : Frame _ d, ∃ w, Models (classAssertion (v := vocab) (.inl p) person :: laws) [] f w := by
  rintro ⟨f,w,rules,_⟩
  simp only [laws,List.forall_mem_cons] at rules
  have root := rules w (f.refl w)
  obtain ⟨u,hu,y,eq,hb⟩ := root.2.2.1 _ (root.1 _ rfl)
  have hy : y = (f.loc u).name (.inl p) := f.inj u (eq.symm.trans (f.rigid w u p))
  exact (rules u hu).2.1 y ⟨(rules u hu).1 y hy,hb⟩

theorem actual_only :
    Entails ⟨laws,singleton,person⟩ actual .here d ∧
    ¬Entails ⟨laws,singleton,person⟩ actual .necessary d := by
  constructor
  · exact (membership_iff laws actual d ⟨p,person⟩ .here).2
      (fun _ _ h => h.2 _ (List.mem_singleton_self _))
  · intro h
    have hp := h (worlds d) false (actual_model d) true (.inl rfl) (fixed true) rfl
    simp [person,Expr.eval,worlds] at hp

/-- The OWL spelling used in examples/actual.ttl. Running the same singleton
    test as a class assertion and as a subclass axiom gives different answers. -/
def exampleOWL : OWLSource vocab where
  axioms := [.disjointClasses [person,building],.classMember (.inl p) person,
    .core (.sub person (.diamond building))]
  lhs := singleton
  rhs := person

theorem owl_actual_only :
    OWLEntails exampleOWL .here d ∧ ¬OWLEntails exampleOWL .necessary d := by
  rw [owl_entails_iff exampleOWL rfl,owl_entails_iff exampleOWL rfl]
  exact actual_only d

/-- If p is a person, the entire local domain must be the singleton {p}.
    The extra object at the successor refutes the necessary inclusion.
    Searching only among objects carried from the root would miss it. -/
def rootLaw : Statement vocab := .sub (.someR .top (.conj singleton person)) singleton

theorem new_object :
    Entails ⟨[rootLaw],.top,singleton⟩ actual .here d ∧
    ¬Entails ⟨[rootLaw],.top,singleton⟩ actual .necessary d := by
  constructor
  · intro f w h x _
    exact h.1 w (f.refl w) rootLaw (List.mem_singleton_self _) x
      ⟨_,trivial,rfl,h.2 ⟨p,person⟩ (List.mem_singleton_self _)⟩
  · have ok : Models [rootLaw] actual (worlds d) false := by
      refine ⟨?_,(actual_model d).2⟩
      intro u _ k hk
      obtain rfl := List.mem_singleton.mp hk
      rintro x ⟨y,_,_,hp⟩
      cases u with
      | false => exact Subtype.ext (x.property.resolve_right (by decide))
      | true => simp [Expr.eval,person,worlds] at hp
    intro h
    have eq := h (worlds d) false ok true (.inl rfl) ⟨true,Or.inr rfl⟩ trivial
    exact Bool.noConfusion (congrArg Subtype.val eq)

end ModalEL.Pointed.Examples
