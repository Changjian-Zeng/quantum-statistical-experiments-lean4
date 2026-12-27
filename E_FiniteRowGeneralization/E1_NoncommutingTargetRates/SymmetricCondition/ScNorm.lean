import Mathlib

namespace SymmetricCondition
open Matrix WithLp Finset
open scoped Matrix.Norms.L2Operator

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H]

theorem column_le (K : Matrix H U ℂ) (c : U) : ‖toLp 2 (K.col c)‖ ≤ ‖K‖ := by
  have h := K.l2_opNorm_mulVec (PiLp.single 2 c (1 : ℂ))
  rw [PiLp.ofLp_single,mulVec_single_one,PiLp.norm_single,norm_one,mul_one] at h
  exact h

theorem entry_le (K : Matrix H U ℂ) (r : H) (c : U) : ‖K r c‖ ≤ ‖K‖ :=
  (PiLp.norm_apply_le (toLp 2 (K.col c)) r).trans (column_le K c)

theorem projection_entry_le {E : Matrix U U ℂ} (hs : Eᴴ = E) (hi : E * E = E) (r c : U) :
    ‖E r c‖ ≤ 1 := by
  have h := E.l2_opNorm_conjTranspose_mul_self
  rw [hs,hi] at h
  apply (entry_le E r c).trans
  nlinarith [norm_nonneg E]

omit [Fintype U] [DecidableEq U] in
theorem dual_column_eq (K : Matrix H U ℂ) (y : H → ℂ) (c : U) :
    (∑ r, star (y r) * K r c) = inner ℂ (toLp 2 y) (toLp 2 (K.col c)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem dual_column_le (K : Matrix H U ℂ) (y : H → ℂ) (hy : ‖toLp 2 y‖ ≤ 1) (c : U) :
    ‖∑ r, star (y r) * K r c‖ ≤ ‖K‖ := by
  rw [dual_column_eq]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (column_le K c))

theorem norm_of_columns (K : Matrix H U ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c : U, ‖toLp 2 (K.col c)‖ ≤ b) :
    ‖K‖ ≤ Fintype.card U * b := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖toLp 2 (K *ᵥ x.ofLp)‖ ≤ _
  have he : toLp 2 (K *ᵥ x.ofLp) = ∑ c, x c • toLp 2 (K.col c) := by
    apply PiLp.ext
    intro r
    simp [ofLp_sum,mulVec,dotProduct,mul_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : U, b * ‖x‖ := by
      refine sum_le_sum fun c _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul (h c) (PiLp.norm_apply_le x c) (norm_nonneg _) hb
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem norm_of_dual (K : Matrix H U ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y : H → ℂ, ‖toLp 2 y‖ ≤ 1 → ∀ c : U, ‖∑ r, star (y r) * K r c‖ ≤ b) :
    ‖K‖ ≤ Fintype.card U * b := by
  apply norm_of_columns K hb
  intro c
  let z : EuclideanSpace ℂ H := toLp 2 (K.col c)
  change ‖z‖ ≤ b
  by_cases hz : z = 0
  · rwa [hz,norm_zero]
  let v := (↑‖z‖ : ℂ)⁻¹ • z
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
  have hs := h v.ofLp (by rw [toLp_ofLp,hv]) c
  rw [dual_column_eq,toLp_ofLp] at hs
  change ‖inner ℂ ((↑‖z‖ : ℂ)⁻¹ • z) z‖ ≤ b at hs
  rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_conj,norm_inv,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)] at hs
  exact hs

end SymmetricCondition
