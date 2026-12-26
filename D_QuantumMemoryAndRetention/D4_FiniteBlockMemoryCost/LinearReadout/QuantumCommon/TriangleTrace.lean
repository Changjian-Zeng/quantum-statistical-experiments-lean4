import QuantumCommon.Core

/-! Controlling a Gram matrix by the total of the squared column errors. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

theorem triangle_diagonal (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ((Aᴴ * A) i i).re = ∑ t, ‖A t i‖^2 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]

theorem triangle_trace (X A : Matrix (Fin d) (Fin d) ℂ) {τ : ℝ}
    (hx : Xᴴ * X = 1) (hx' : X * Xᴴ = 1)
    (hc : ∀ i, ∑ t, ‖A t i - X t i‖^2 ≤ 4*τ^2)
    (ht : τ^2 = 1/(4096*(d:ℝ))) :
    (Xᴴ * A - 1)ᴴ * (Xᴴ * A - 1) ≤
      (((1/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have he : Xᴴ * A - 1 = Xᴴ * (A-X) := by rw [Matrix.mul_sub, hx]
  rw [he, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc X, hx', Matrix.one_mul]
  let E := A-X
  have hs : (Eᴴ * E).trace.re ≤ (1/32:ℝ)^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, triangle_diagonal]
    calc
      _ ≤ ∑ _i : Fin d, 4*τ^2 := Finset.sum_le_sum fun i _ => hc i
      _ = (d:ℝ) * (4*τ^2) := by simp
      _ ≤ _ := by
        rw [ht]
        by_cases h : d = 0
        · norm_num [h]
        · have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero h
          field_simp
          norm_num
  refine le_trans ((loewnerLE_iff_le _ _).mp
    (psd_le_trace_re_smul_one (Matrix.posSemidef_conjTranspose_mul_self E))) ?_
  rw [← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
  exact (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hs)).nonneg

end QuantumCommon
