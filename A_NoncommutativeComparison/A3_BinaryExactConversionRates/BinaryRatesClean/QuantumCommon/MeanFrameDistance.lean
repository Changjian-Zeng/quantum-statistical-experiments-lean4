import QuantumCommon.MeanFrameDistanceBase

/-! The uniform test estimate is equivalent to a sum of squared
trace distances. In both formulations the common recovery channel
is chosen before any label or test. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

theorem frame_accuracy_iff (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (ht : ∀ i, (A i).trace = (B i).trace) (U : CPTPMap J I) :
    MeanAccuracy A B U ↔
      4 * (∑ i, (traceDist (A i) (U.apply (B i)) (ha i).1 (U.apply_posSemidef (hb i)).1)^2) ≤
      (∑ i, A i).trace.re * (meanMoment A - meanMoment B) := by
  have htr (i : τ) : (A i).trace = (U.apply (B i)).trace := by rw [U.apply_trace,ht]
  constructor
  · intro h
    choose E he _ hE using
      fun i => frame_trace_optimum (ha i).1 (U.apply_posSemidef (hb i)).1 (htr i)
    simpa only [hE] using h E he
  · intro h E he
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)) h
    intro i _
    have e := frame_trace_le (ha i).1 (U.apply_posSemidef (hb i)).1 (htr i) (he i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2

theorem frame_restore_distance [Nonempty I] (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (h : Exact A B) :
    ∃ U : CPTPMap J I,
      4 * (∑ i, (traceDist (A i) (U.apply (B i)) (ha i).1 (U.apply_posSemidef (hb i)).1)^2) ≤
      (∑ i, A i).trace.re * (meanMoment A - meanMoment B) := by
  obtain ⟨U,hu⟩ := mean_test_restore ha hb h
  obtain ⟨T,hT⟩ := h
  exact ⟨U,(frame_accuracy_iff ha hb (fun i => by rw [← hT i,T.apply_trace]) U).mp hu⟩

end QuantumCommon
