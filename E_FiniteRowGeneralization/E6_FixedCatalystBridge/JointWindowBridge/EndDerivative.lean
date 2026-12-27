import OpenEdge
import JumpColumn
import JumpRead
import JumpIntegral

noncomputable section
namespace LieMemory
open Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {Y : ℝ → Space d} {B : ℝ} {K : Set ℝ}

theorem continued_zero_deriv (hk : IsCompact K) (hm : Measurable Y)
    (hh : ∀ u, (Y u).IsHermitian) (hb : ∀ u, ‖Y u‖ ≤ B) (ho : ∀ u ∉ K, Y u = 0)
    {z : ℂ} (hz : z ∉ arcSupport K) :
    HasDerivAt (fun s : ℝ => continued (expLine_scaled hm hh hb s) z)
      (cauchyField (signedData Y) z) 0 := by
  let S := expLine_scaled hm hh hb
  let D : ℝ →ₗ[ℝ] (ℝ → Space d) := (LinearMap.id (R := ℝ) (M := ℝ)).smulRight Y
  have hm' (r : ℝ) : Measurable (D r) := measurable_const.smul hm
  have hb' (r : ℝ) : ∃ M : ℝ, ∀ u, ‖D r u‖ ≤ M := by
    refine ⟨‖r‖ * B,fun u => ?_⟩
    change ‖r • Y u‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)
  obtain ⟨T,hT⟩ := log_multiplier D hm' hb'
  let A := T 1
  have hA (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, A v t = onFiber (signedData Y t)ᵀ (v t) := by
    have h := hT 1 v
    rw [show D 1 = Y from one_smul ℝ Y] at h
    exact h
  have he (s : ℝ) (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, exp (s • A) v t = onFiber (circleData (S s).P t)ᵀ (v t) := by
    filter_upwards [operator_exp_transpose_ae (hT s) v] with t ht
    have e : T s = s • A := by unfold A; rw [← map_smul,smul_eq_mul,mul_one]
    rw [e] at ht
    rw [show (S s).P = (fun u => exp (D s u)) from rfl,circleData_exp,ht]
  obtain ⟨L,hL⟩ := jump_read d (arcSupport_compact hk) hz
  have hj (s : ℝ) : continued (S s) z = 1 + L (jumpColumn (exp (s • A))) := by
    unfold continued
    rw [hL _ _ (S s).pair.jump_integrable _ ((S s).pair.jump_columns (S s).weight (he s))]
    filter_upwards [(S s).pair.jump_ae] with t ht h
    have h₀ : circleData (S s).P t = 1 := by
      rw [show circleData (S s).P t = _ from expLine_scaled_circle hm hh hb s t,
        signedData_off ho t h,smul_zero,NormedSpace.exp_zero]
    rw [ht,h₀,sub_self,zero_mul]
  have hf := (L.hasFDerivAt.comp_hasDerivAt 0 (jumpColumn_deriv A)).const_add (1 : Space d)
  have ho' := ae_of_all circleLaw (signedData_off ho)
  have hd := hL _ _ ((signedData_memLp hm hb).integrable (by simp)) ho'
    ((jumpColumn_base hA).mono fun t ht => by rw [(signedData_hermitian hh t).eq,ht])
  rw [hd] at hf
  exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hj)

end LieMemory
