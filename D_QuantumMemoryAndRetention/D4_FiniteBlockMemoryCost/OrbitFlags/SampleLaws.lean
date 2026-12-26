import SamplingBox

noncomputable section
namespace LieMemory
open Metric MeasureTheory
open scoped ENNReal

def centeredLaw (p : ℕ) (δ : ℝ) : Measure (Coordinates p) :=
  (volume (closedBall (0 : Coordinates p) δ))⁻¹ • volume.restrict (closedBall 0 δ)

theorem centered_law (p : ℕ) {δ : ℝ} (hd : 0 < δ) :
    IsProbabilityMeasure (centeredLaw p δ) ∧
    (∀ᵐ x ∂centeredLaw p δ, x ∈ closedBall 0 δ) ∧
    (∃ D : ℝ, 0 < D ∧ centeredLaw p δ ≤ ENNReal.ofReal D • volume) ∧
    MeasurePreserving (fun x => -x) (centeredLaw p δ) (centeredLaw p δ) := by
  let K := closedBall (0 : Coordinates p) δ
  have hp : 0 < volume K := measure_closedBall_pos volume _ hd
  have hf : volume K ≠ ∞ := measure_closedBall_lt_top.ne
  have hm : MeasurableSet K := measurableSet_closedBall
  unfold centeredLaw
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp.ne' hf
  · rw [ae_iff,smul_apply,ae_iff.mp (ae_restrict_mem (μ := volume) hm),smul_zero]
  · have h : 0 < (volume K).toReal := ENNReal.toReal_pos hp.ne' hf
    refine ⟨(volume K).toReal⁻¹,inv_pos.mpr h,?_⟩
    rw [ENNReal.ofReal_inv_of_pos h,ENNReal.ofReal_toReal hf]
    intro s
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) bot_le
  · have e : (Neg.neg ⁻¹' K) = K := by
      ext x
      simp [K,mem_closedBall,dist_zero_right]
    have h := (Measure.measurePreserving_neg volume).restrict_preimage hm
    rw [e] at h
    exact h.smul_measure (volume K)⁻¹

theorem time_law {τ : ℝ} (ht : 0 < τ) :
    let ν := ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc τ (2*τ))
    IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, t ∈ Set.Icc τ (2*τ)) := by
  dsimp only
  refine ⟨⟨?_⟩,?_⟩
  · rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul,Real.volume_Icc,
      show 2*τ-τ = τ by ring,ENNReal.ofReal_inv_of_pos ht]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
  · rw [ae_iff,smul_apply,ae_iff.mp (ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := τ) (b := 2*τ))),smul_zero]

end LieMemory
