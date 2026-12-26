import QuantumCommon.MeanFrameDistance
import QuantumCommon.MeanDualFaithful

/-! The sum of squared trace distances attains the upper estimate
already for faithful commuting qubit rows with arbitrarily small
positive loss. The optimum is over all reverse quantum channels. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

def frameDistanceLoss (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (U : CPTPMap J I) : ℝ :=
  ∑ i, (traceDist (A i) (U.apply (B i)) (ha i).1.1 (U.apply_posSemidef (hb i).1).1)^2

theorem frameDistanceLoss_le (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (U : CPTPMap J I) (h : MeanAccuracy A B U) :
    4 * frameDistanceLoss ha hb U ≤ (∑ i, A i).trace.re * (meanMoment A - meanMoment B) :=
  (frame_accuracy_iff (fun i => (ha i).1) (fun i => (hb i).1)
    (fun i => (ha i).2.trans (hb i).2.symm) U).mp h

theorem frameDistanceLoss_ge (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (U : CPTPMap J I) {E : τ → Sq I} (he : ∀ i, BinaryEffect (E i)) :
    (∑ i, ((A i - U.apply (B i)) * E i).trace.re ^ 2) ≤ frameDistanceLoss ha hb U := by
  refine Finset.sum_le_sum ?_
  intro i _
  have e := frame_trace_le (ha i).1.1 (U.apply_posSemidef (hb i).1).1
    (by rw [U.apply_trace,(ha i).2,(hb i).2]) (he i)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) e 2

theorem frame_factor_limit {u v : ℝ} (h : ∀ c : ℝ, 4 < c → u < c*v) : u/4 ≤ v := by
  by_contra! he
  have hp : 0 < v := by linarith [h 5 (by norm_num)]
  have h' : 4 < u/v := (lt_div_iff₀ hp).mpr (by linarith)
  exact (h _ h').ne (div_mul_cancel₀ _ hp.ne').symm

theorem frame_distance_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ (X Y : Fin 2 → Sq (Fin 2)) (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)),
      Exact X Y ∧ meanMoment X - meanMoment Y ∈ Set.Ioo (0:ℝ) ε ∧
      (∑ i, X i).trace.re * (meanMoment X - meanMoment Y) ∈ Set.Ioo (0:ℝ) ε ∧
      IsLeast (Set.range (frameDistanceLoss (fun i => (hx i).isQuantumState)
        (fun i => (hy i).isQuantumState)))
        ((∑ i, X i).trace.re * (meanMoment X - meanMoment Y) / 4) ∧
      ∀ c : ℝ, 4 < c → ∀ U : CPTPMap (Fin 2) (Fin 2),
        (∑ i, X i).trace.re * (meanMoment X - meanMoment Y) <
          c * frameDistanceLoss (fun i => (hx i).isQuantumState) (fun i => (hy i).isQuantumState) U := by
  obtain ⟨X,Y,hx,hy,h,⟨U,hu⟩,hd,hg,E,he,hE⟩ := mean_faithful_sharp hε
  let a := fun i => (hx i).isQuantumState
  let b := fun i => (hy i).isQuantumState
  let u := (∑ i, X i).trace.re * (meanMoment X - meanMoment Y)
  have hh (V : CPTPMap (Fin 2) (Fin 2)) (c : ℝ) (hc : 4 < c) :
      u < c * frameDistanceLoss a b V :=
    (hE c hc V).trans_le (mul_le_mul_of_nonneg_left (frameDistanceLoss_ge a b V he) (by linarith))
  refine ⟨X,Y,hx,hy,h,hd,hg,⟨⟨U,?_⟩,?_⟩,fun c hc V => hh V c hc⟩
  · have ht : 4 * frameDistanceLoss a b U ≤ u := frameDistanceLoss_le a b U hu
    exact le_antisymm (show frameDistanceLoss a b U ≤ u/4 by linarith) (frame_factor_limit (hh U))
  · rintro _ ⟨V,rfl⟩
    exact frame_factor_limit (hh V)

end QuantumCommon
