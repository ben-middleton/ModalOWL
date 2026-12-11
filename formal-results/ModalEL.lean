import ModalEL.SurfaceBounds
import ModalEL.RangeExample
import ModalEL.DataTransport
import ModalEL.LowerBound
import ModalEL.Examples

/-! Section 4 of the accompanying paper. The reduction bounds ordinary query
counts and sizes on decoded OWL abstract syntax after datatype compilation.
Correctness assumes an ordinary consistency oracle. No time bound on the oracle
or range condition on the input is needed for this reduction. -/
namespace ModalEL

private theorem scale_mono {a b : Nat} (h : a ≤ b) :
    testCount (scale a) ≤ testCount (scale b) ∧ factCount (scale a) ≤ factCount (scale b) := by
  have children := Nat.mul_le_mul h (Nat.add_le_add_left h 1)
  have tests := Nat.add_le_add_left children 1
  have pairs := Nat.mul_le_mul h h
  have rows := Nat.add_le_add (Nat.add_le_add h h) pairs
  exact ⟨tests,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left tests 1) pairs)
    (Nat.mul_le_mul children rows)⟩

/-- One pair of classes. Bounds are functions of the surface input size before
expansion of n-ary axioms, modal flattening, or saturation. -/
theorem full_profile (o : OWLSource v) (d : DataMap (Slots o.normalize.table)) {oracle}
    (correct : CorrectOnQueries d o.normalize.compile oracle) :
    let answer := o.normalize.decideSubsumption oracle
    let b := normalizedBudget o.nodes
    (answer.1 = true ↔ ¬∃ f : Frame _ d, o.counter f) ∧
    answer.2 ≤ (factCount (scale b))^2 * testCount (scale b) ∧
    ∀ fs : List (Fact (Slots o.normalize.table)), fs.length ≤ factCount (Slots o.normalize.table) →
      ∀ k q, q ∈ (requestsFor o.normalize.compile fs k).queries →
        (q.map Ax.nodes).sum ≤ (2*b + factCount (scale b) + 4)*(b+14) := by
  obtain ⟨calls,size⟩ := resources o.normalize oracle
  have bound := normalize_size o
  obtain ⟨tests,facts⟩ := scale_mono bound
  refine ⟨verifyOWL o d correct,Nat.le_trans calls (Nat.mul_le_mul (Nat.pow_le_pow_left facts _) tests),?_⟩
  intro fs len k q mem
  apply Nat.le_trans (size fs len k q mem)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Use a reasoner whose input uses only the ordinary OWL class alphabet. -/
theorem full_profile_ordinary (o : OWLSource v) (d : DataMap (Slots o.normalize.table)) (oracle)
    (correct : ∀ fs : List (Fact (Slots o.normalize.table)), fs.length ≤ factCount (Slots o.normalize.table) →
      ∀ k q, q ∈ (requestsFor o.normalize.compile fs k).queries →
        (oracle (SingleAlphabet.exportQuery q) = true ↔ Consistent d (SingleAlphabet.exportQuery q))) :
    let answer := o.normalize.decideSubsumption (oracle ∘ SingleAlphabet.exportQuery)
    let b := normalizedBudget o.nodes
    (answer.1 = true ↔ ¬∃ f : Frame _ d, o.counter f) ∧
    answer.2 ≤ (factCount (scale b))^2 * testCount (scale b) ∧
    ∀ fs : List (Fact (Slots o.normalize.table)), fs.length ≤ factCount (Slots o.normalize.table) →
      ∀ k q, q ∈ (requestsFor o.normalize.compile fs k).queries →
        ((SingleAlphabet.exportQuery q).map Ax.nodes).sum ≤
          (2*b + factCount (scale b) + 4)*(b+14) := by
  simpa only [SingleAlphabet.export_size] using
    full_profile o d (SingleAlphabet.correct_on_queries o.normalize.compile d oracle correct)

/-- A reasoner for an admissible datatype map can be used for any other map
agreeing on the exact type of each decoded literal in the finite vocabulary. -/
theorem oracle_transport {s} {d e : DataMap s} (agree : DataTransport.Agree d e)
    (o : Input s) {oracle} (correct : CorrectOnQueries d o oracle) : CorrectOnQueries e o oracle :=
  fun fs len k q mem => (correct fs len k q mem).trans (DataTransport.consistency_equiv _ _ agree q)

end ModalEL
