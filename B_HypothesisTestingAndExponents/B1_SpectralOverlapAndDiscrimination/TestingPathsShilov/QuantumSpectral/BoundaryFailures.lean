import QuantumSpectral.CompactDominance
import QuantumSpectral.EqualTrace
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Filter ZeroInterDuality

theorem empty_labels :
    SparseTrials (fun _ : Empty => (0 : Space 1)) 0 ∧
      ¬ TrialMax (fun _ : Empty => (0 : Space 1)) 0 := by
  constructor
  · intro ε _
    apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro f hf
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero]
    exact le_of_not_gt fun h => by
      simpa using positive_trace_of_trial PosSemidef.zero hn hf h
  · intro h
    exact (h 0 _ (empty_trial 1)).elim (fun i _ => nomatch i)

def zeroOrUnit (i : Bool) : Space 1 := if i then 1 else 0

theorem missing_weight :
    TrialMax zeroOrUnit 1 ∧ ¬ ∃ w : Bool → ℝ, Prior w ∧ (∀ i, 0 < w i) ∧
      MixedDom zeroOrUnit 1 1 w := by
  refine ⟨fun _ _ _ => ⟨true,le_rfl⟩,?_⟩
  rintro ⟨w,hw,pos,h⟩
  have ha (i) : (zeroOrUnit i).PosSemidef := by
    cases i
    · exact PosSemidef.zero
    · exact PosSemidef.one
  have step := (mixed_iff_trials ha PosSemidef.one hw.1).mp h _ (trial_trace 1 1)
  have mass := hw.2
  simp [zeroOrUnit] at step
  simp at mass
  linarith [pos false]

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [Nonempty K]
  {A : K → Space m} {C : Space m}

theorem compact_equal_trace (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (ht : ∀ i, (A i).trace = C.trace) :
    SparseHit A C ↔ ∃ i, A i = C := by
  have r := compact_dominance ka ha hc
  rw [r.2.2.2.2]
  constructor
  · intro h
    obtain ⟨s,_,p,w,hw,dom⟩ := r.2.1.mp (r.1.mp h) 2
    have pos : ∃ i, 0 < w i := by
      by_contra! bad
      exact one_pos.not_ge (hw.2 ▸ Finset.sum_nonpos (s := Finset.univ) (fun i _ => bad i))
    obtain ⟨i,hi⟩ := pos
    exact ⟨p i,equal_trace_single (fun j => ha (p j)) hc (fun j => ht (p j))
      hw le_rfl (dom 2 le_rfl) i hi⟩
  · rintro ⟨i,rfl⟩ n f _
    exact ⟨i,le_rfl⟩

end QuantumSpectral