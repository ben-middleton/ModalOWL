import ModalEL.Verification

/-! Export both local class alphabets to ordinary OWL class names. Proxy names
occupy the first m slots. Original and marker names occupy the remaining slots. -/
namespace ModalEL.SingleAlphabet
variable {s : Sig}

def encode : Concept s → Concept s
  | .atom i => .atom (s.proxies+i)
  | .proxy i => .atom i.val
  | .conj c b => .conj (encode c) (encode b)
  | .someR r c => .someR r (encode c)
  | c => c

def ordinary : Concept s → Prop
  | .proxy _ => False
  | .conj c b => ordinary c ∧ ordinary b
  | .someR _ c => ordinary c
  | _ => True

def ordinaryAx : Ax s → Prop
  | .sub c b => ordinary c ∧ ordinary b
  | .range _ c | .key c _ _ => ordinary c
  | _ => True

def exportQuery (q : List (Ax s)) := q.map (Ax.mapConcept encode)

private theorem encoded (c : Concept s) : ordinary (encode c) := by
  induction c <;> simp_all [ordinary,encode]

theorem export_ordinary (q : List (Ax s)) (a) (h : a ∈ exportQuery q) : ordinaryAx a := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  cases a <;> simp [Ax.mapConcept,ordinaryAx,encoded]

private theorem encode_nodes (c : Concept s) : (encode c).nodes = c.nodes := by
  induction c <;> simp_all [encode,Concept.nodes]

theorem export_size (q : List (Ax s)) : ((exportQuery q).map Ax.nodes).sum = (q.map Ax.nodes).sum := by
  apply congrArg List.sum
  simp only [exportQuery,List.map_map]
  apply List.map_congr_left; intro a _
  cases a <;> simp [Ax.nodes,Ax.mapConcept,encode_nodes]

private def readNames {d} (l : Local s d) : Local s d :=
  {l with atom := fun i => l.atom (s.proxies+i), proxy := fun i => l.atom i.val}

private theorem read_rel {d} (l : Local s d) : (readNames l).rel = l.rel := by funext k; cases k <;> rfl
private theorem read_data {d} (l : Local s d) : (readNames l).dataRel = l.dataRel := by funext k; cases k <;> rfl

private theorem encode_eval {d} (l : Local s d) (c : Concept s) (x) :
    (encode c).holds l x ↔ c.holds (readNames l) x := by
  induction c generalizing x <;> simp_all [Concept.holds,encode,read_rel,read_data] <;> rfl

private theorem encode_law {d} (l : Local s d) (a : Ax s) :
    (a.mapConcept encode).holds l ↔ a.holds (readNames l) := by
  cases a <;> simp [Ax.mapConcept,Ax.holds,encode_eval,read_rel,read_data] <;> rfl

private def writeNames {d} (l : Local s d) : Local s d :=
  {l with atom := fun i => if h : i < s.proxies then l.proxy ⟨i,h⟩ else l.atom (i-s.proxies)}

private theorem read_write {d} (l : Local s d) : readNames (writeNames l) = l := by
  cases l
  simp [readNames,writeNames,Nat.not_lt_of_ge (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem export_correct (d : DataMap s) (q : List (Ax s)) :
    Consistent d (exportQuery q) ↔ Consistent d q := by
  constructor
  · rintro ⟨l,inh,h⟩
    exact ⟨readNames l,inh,fun a ha => (encode_law l a).1 (h _ (List.mem_map.mpr ⟨_,ha,rfl⟩))⟩
  · rintro ⟨l,inh,h⟩
    refine ⟨writeNames l,inh,?_⟩
    intro a ha
    obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ha
    exact (encode_law _ a).2 ((read_write l).symm ▸ h a hm)

theorem correct_on_queries (o : Input s) (d : DataMap s) (oracle : List (Ax s) → Bool)
    (correct : ∀ fs : List (Fact s), fs.length ≤ factCount s → ∀ k q,
      q ∈ (requestsFor o fs k).queries → (oracle (exportQuery q) = true ↔ Consistent d (exportQuery q))) :
    CorrectOnQueries d o (oracle ∘ exportQuery) :=
  fun fs len k q mem => (correct fs len k q mem).trans (export_correct d q)

end ModalEL.SingleAlphabet
