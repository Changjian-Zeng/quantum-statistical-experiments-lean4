import QuantumCommon.Core

/-! Ordered initial segments of finite rank-one decompositions. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} {d : ℕ}

def prefixEffect (x : Fin d → F → ℂ) (i : Fin d) : Matrix F F ℂ :=
  ∑ k ∈ Finset.Iic i, vecProj (x k)

theorem prefix_frame [DecidableEq F] (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hx : ∑ k, vecProj (x k) = 1) (hp : ∀ k, 0 ≤ p k) (hd : Antitone p) (i : Fin d) :
    (prefixEffect x i).PosSemidef ∧ prefixEffect x i ≤ 1 ∧
      (p i : ℂ) • prefixEffect x i ≤ ∑ k, (p k : ℂ) • vecProj (x k) := by
  unfold prefixEffect
  refine ⟨Matrix.posSemidef_sum _ fun k _ => vecProj_posSemidef _, ?_, ?_⟩
  · rw [← hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => (vecProj_posSemidef _).nonneg
  · rw [Finset.smul_sum]
    refine le_trans (b := ∑ k ∈ Finset.Iic i, (p k : ℂ) • vecProj (x k)) ?_ ?_
    · refine Finset.sum_le_sum fun k hk => ?_
      rw [← sub_nonneg, ← sub_smul]
      exact ((vecProj_posSemidef _).smul
        (by exact_mod_cast sub_nonneg.mpr (hd (Finset.mem_Iic.mp hk)))).nonneg
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => ((vecProj_posSemidef _).smul (by exact_mod_cast hp k)).nonneg

variable [Fintype F]

private theorem prefix_projector_trace (x y : F → ℂ) :
    (vecProj x * vecProj y).trace.re = ‖star x ⬝ᵥ y‖ ^ 2 := by
  have ht (A : Matrix F F ℂ) : (A * vecProj y).trace = star y ⬝ᵥ (A *ᵥ y) := by
    rw [vecProj, Matrix.mul_vecMulVec]
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, mul_comm]
  have hv : vecProj x *ᵥ y = (star x ⬝ᵥ y) • x := by
    rw [vecProj, Matrix.vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  rw [ht, hv, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct y x,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- No orthogonality is needed for this overlap identity. -/
theorem prefix_trace (x y : Fin d → F → ℂ) (i j : Fin d) :
    (prefixEffect x i * prefixEffect y j).trace.re =
      ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, ‖star (x k) ⬝ᵥ y l‖ ^ 2 := by
  simp only [prefixEffect, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, prefix_projector_trace]
  exact Finset.sum_comm

end QuantumCommon
