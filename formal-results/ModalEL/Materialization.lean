import ModalEL.Product
import ModalEL.Finite
import ModalEL.Completeness

namespace ModalEL
variable {s : Sig} {d : DataMap s}

/-- A single binary product preserves every axiom of the test and reflects
each positive concept in the given finite observation list. -/
private theorem combine (q : Trial s) (cs : List (Concept s)) (p r : Point s d)
    (hp : q.admits p) (hr : q.admits r) : ∃ k : Point s d, q.admits k ∧
      ∀ c ∈ cs, c.holds k.loc k.pt ↔ c.holds p.loc p.pt ∧ c.holds r.loc r.pt := by
  let all := q.yes ++ q.no ++ cs
  let req := q.laws.flatMap Ax.requests ++ all.flatMap Concept.requests
  let k : Point s d := ⟨Product.model req p.loc r.loc,(p.pt,r.pt)⟩
  have exactC (c : Concept s) (hc : c ∈ all) :
      c.holds k.loc k.pt ↔ c.holds p.loc p.pt ∧ c.holds r.loc r.pt :=
    Product.concept req p.loc r.loc c (fun e he =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,he⟩)) _
  refine ⟨k,⟨fun a ha => Product.law req p.loc r.loc a (fun e he =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,he⟩)) (hp.1 a ha) (hr.1 a ha),?_,?_⟩,?_⟩
  · intro c hc
    exact (exactC c (by simp [all,hc])).2 ⟨hp.2.1 c hc,hr.2.1 c hc⟩
  · intro c hc hy
    exact hp.2.2 c hc ((exactC c (by simp [all,hc])).1 hy).1
  · intro c hc; exact exactC c (by simp [all,hc])

theorem simultaneous (q : Trial s) (cs : List (Concept s)) (sat : ∃ p : Point s d, q.admits p) :
    ∃ p : Point s d, q.admits p ∧ ∀ c ∈ cs, c.holds p.loc p.pt →
      ∀ r : Point s d, q.admits r → c.holds r.loc r.pt := by
  classical
  induction cs with
  | nil => obtain ⟨p,hp⟩ := sat; exact ⟨p,hp,by simp⟩
  | cons c cs ih =>
    obtain ⟨p,hp,least⟩ := ih
    by_cases h : ∀ r : Point s d, q.admits r → c.holds r.loc r.pt
    · exact ⟨p,hp,by intro b hb; rcases List.mem_cons.mp hb with rfl | h'; exact fun _ => h; exact least _ h'⟩
    · have ex : ∃ r : Point s d, q.admits r ∧ ¬c.holds r.loc r.pt := by simpa using h
      obtain ⟨r,hr,bad⟩ := ex
      obtain ⟨k,hk,eq⟩ := combine q (c::cs) p r hp hr
      refine ⟨k,hk,?_⟩
      intro b hb yes
      obtain ⟨yp,yr⟩ := (eq b hb).1 yes
      rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (bad yr)
      · exact least b hb yp

theorem representative_exists (o : Input s) (fs : List (Fact s)) (t : Seed s)
    (sat : ∃ p : Point s d, Test o fs t p) : ∃ p : Point s d, Representative o fs t p := by
  obtain ⟨r,hr⟩ := sat
  obtain ⟨p,hp,least⟩ := simultaneous (asTrial o fs t) ((observations s).map Obs.concept)
    ⟨r,(asTrial_spec ..).2 hr⟩
  refine ⟨p,(asTrial_spec ..).1 hp,?_⟩
  intro e he k hk
  exact (obs_spec k e).1 (least e.concept (List.mem_map.mpr ⟨e,mem_obs e,rfl⟩)
    ((obs_spec ..).2 he) k ((asTrial_spec ..).2 hk))

theorem closed_iff_counter (o : Input s) (fs : List (Fact s)) (closed : Closed d o fs)
    (sound : ∀ f : Frame s d, Counter o f → Invariant o f fs) :
    .clash ∉ fs ↔ ∃ f : Frame s d, Counter o f := by
  exact ⟨fun h => counter_of_closed closed h (representative_exists o fs),
    fun ⟨f,h⟩ => (sound f h).2.2⟩

end ModalEL
