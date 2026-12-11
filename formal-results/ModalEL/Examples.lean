import ModalEL.Normalization
import ModalEL.Datatypes

namespace ModalEL.Examples
open ModalEL

/-- The key example in Section 4. The query is equality of the two rigid
individuals, expressed as subsumption between their singleton classes. -/
def keyVocab : Vocabulary := ⟨2,0,1⟩
private def a : Individual keyVocab := .inl (0 : Fin 2)
private def b : Individual keyVocab := .inl (1 : Fin 2)
private def field : DRole := .named 0
private def edge : Role := .named 0

def keyExample : OWLSource keyVocab where
  axioms := [.core (.key (.atom 1) [] [field]), .dataAssertion a field (0 : Fin 1),
    .dataAssertion b field (0 : Fin 1), .classMember a (.diamond (.atom 0)),
    .core (.sub (.atom 0) (.atom 1)),
    .core (.sub (.atom 0) (.someR edge (.conj (.nom b) (.atom 1)))) ]
  lhs := .nom a
  rhs := .nom b

theorem keyExample_entails {m d} (f : Frame (keyVocab.sig m) d) : ¬keyExample.counter f := by
  rintro ⟨laws,w,x,hx,hne⟩
  have useAt (v : f.World) := laws v
  simp only [keyExample,List.forall_mem_cons] at useAt
  obtain ⟨u,_,y,hPlace,hC⟩ := (useAt w).2.2.2.1
  have ha : y = (f.loc u).name a :=
    f.inj u (hPlace.symm.trans (f.rigid w u (0 : Fin 2)))
  subst y
  have hDa := (useAt u).2.2.2.2.1 _ hC
  obtain ⟨z,_,hb,hDb⟩ := (useAt u).2.2.2.2.2.1 _ hC
  change z = (f.loc u).name b at hb
  subst z
  have eq := (useAt u).1 _ _ hDa hDb ((f.loc u).named_ok a) ((f.loc u).named_ok b)
    (fun _ h => False.elim (List.not_mem_nil h)) (by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨d.lit (0 : Fin 1),(useAt u).2.1,(useAt u).2.2.1⟩)
  change x = (f.loc w).name a at hx
  exact hne (hx.trans (f.inj w ((f.rigid w u (0 : Fin 2)).trans
    ((congrArg (f.place u) eq).trans (f.rigid u w (1 : Fin 2))))))

theorem keyExample_classifies (d : DataMap (Slots keyExample.normalize.table)) {oracle}
    (ok : CorrectOnQueries d keyExample.normalize.compile oracle) :
    (keyExample.normalize.decideSubsumption oracle).1 = true :=
  (verifyOWL _ d ok).2 (fun ⟨f,h⟩ => keyExample_entails f h)

def domainVocab : Vocabulary := ⟨1,0,0⟩
private def oneName : Individual domainVocab := .inl (0 : Fin 1)

def domainExample : OWLSource domainVocab where
  axioms := [.classMember oneName (.diamond (.atom 0)),
    .core (.sub (.someR .top (.conj (.nom oneName) (.atom 0))) (.nom oneName))]
  lhs := .top
  rhs := .nom oneName

private def fiber (w : Bool) := {x : Bool // x = false ∨ w = false}
private def fixed (w : Bool) : fiber w := ⟨false,Or.inl rfl⟩

/-- The root has two objects. The only object in its proper successor is the
rigid individual. The atom is true just at the successor. -/
def twoWorlds {m} (d : DataMap (domainVocab.sig m)) : Frame _ d where
  World := Bool
  nonempty := ⟨false⟩
  Object := Bool
  loc w := {
    Obj := fiber w, name := fun _ => fixed w, named := fun x => x.val = false,
    named_ok := fun _ => rfl, atom := fun _ _ => w = true,
    op := fun _ _ _ => False, dp := fun _ _ _ => False, proxy := fun _ _ => False }
  inhabited w := ⟨fixed w⟩
  place _ x := x.val
  inj _ := Subtype.ext
  rigid _ _ _ := rfl
  acc w u := w = false ∨ w = u
  refl _ := Or.inr rfl
  trans := by rintro w u t (root|rfl) h; exact .inl root; exact h

theorem varying_domains_counter {m} (d : DataMap (domainVocab.sig m)) :
    domainExample.counter (twoWorlds d) := by
  constructor
  · intro w k hk
    simp only [domainExample,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact ⟨true,by cases w <;> simp [twoWorlds],fixed true,rfl,rfl⟩
    · rintro x ⟨y,_,_,hw⟩
      change w = true at hw
      exact Subtype.ext (x.property.resolve_right (by simp [hw]))
  · exact ⟨false,⟨true,Or.inr rfl⟩,trivial,fun h => Bool.noConfusion (congrArg Subtype.val h)⟩

/-- The same query holds whenever the placement images are constant. -/
theorem constant_domains_entail {m d} (f : Frame (domainVocab.sig m) d)
    (constant : ∀ w u (x : (f.loc w).Obj), ∃ y, f.place w x = f.place u y) :
    ¬domainExample.counter f := by
  rintro ⟨laws,w,x,_,hne⟩
  have atWorld (u) := laws u
  simp only [domainExample,List.forall_mem_cons] at atWorld
  obtain ⟨u,_,z,eq,hK⟩ := (atWorld w).1
  have hz : z = (f.loc u).name oneName := f.inj u (eq.symm.trans (f.rigid w u (0 : Fin 1)))
  obtain ⟨y,hy⟩ := constant w u x
  have eqName := (atWorld u).2.1 y ⟨z,trivial,hz,hK⟩
  exact hne (f.inj w (hy.trans ((congrArg (f.place u) eqName).trans (f.rigid u w (0 : Fin 1)))))

end ModalEL.Examples
