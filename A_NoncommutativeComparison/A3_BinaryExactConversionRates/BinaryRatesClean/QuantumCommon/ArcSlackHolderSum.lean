import QuantumCommon.ArcSlackHolder
import Mathlib.Analysis.MeanInequalitiesPow

/-! Weighted finite power means without a normalization assumption. -/
namespace QuantumCommon
open Filter Topology
set_option maxHeartbeats 600000

variable {I : Type} [Fintype I] {p : ℝ} {w f : I → ℝ}

theorem arcSlackHolder_sum (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, w i * f i ≤ (∑ i, w i)^(1-1/p) * (∑ i, w i * f i ^ p)^(1/p) := by
  let B := ∑ i, w i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hw i
  have hC : 0 ≤ ∑ i, w i * f i ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _)
  rcases hB.eq_or_lt with h|h
  · have hz (i : I) : w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp h.symm i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero (f := fun i => w i * f i) (fun i _ => by rw [hz,zero_mul])]
    exact mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hC _)
  let z := fun i => w i / B
  have hz : ∑ i, z i = 1 := by
    unfold z
    rw [← Finset.sum_div]
    exact div_self h.ne'
  have he := Real.arith_mean_le_rpow_mean Finset.univ z f
    (fun i _ => div_nonneg (hw i) h.le) hz (fun i _ => hf i) hp
  simp only [z,div_mul_eq_mul_div,← Finset.sum_div] at he
  rw [div_le_iff₀ h, Real.div_rpow hC h.le] at he
  apply he.trans_eq
  rw [Real.rpow_sub h,Real.rpow_one]
  ring

theorem arcSlackHolder_sum_le (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, w i ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, w i * f i ≤ (∑ i, w i)^(1-1/p) * (∑ i, f i ^ p)^(1/p) := by
  apply (arcSlackHolder_sum hp hw hf).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hw i) _)
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (Real.rpow_nonneg (hf i) _) (hu i))
    (by positivity)

end QuantumCommon
