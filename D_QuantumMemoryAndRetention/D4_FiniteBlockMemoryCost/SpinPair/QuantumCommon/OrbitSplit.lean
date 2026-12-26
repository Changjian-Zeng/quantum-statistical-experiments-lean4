import QuantumCommon.Core

/-! A quadratic estimate for the loss of mass under a measurement. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {E X M : Matrix F F ℂ} {u : ℝ}

private theorem split_trace_nonneg (hm : M.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ (M * X).trace.re := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose] at hA
  rw [hA, Matrix.mul_assoc, trace_mul_comm]
  exact (Complex.le_def.mp (hx.mul_mul_conjTranspose_same A).trace_nonneg).1

/-- The effect can be retained on the error term before applying its upper bound. -/
private theorem split_with_effect (he : E.IsHermitian) (hx : X.PosSemidef)
    (hm : M.PosSemidef) (hu : 0 < u) :
    (1-u) * (M*X).trace.re ≤ (M*(E*X*E)).trace.re +
      (1/u - 1) * (M*((1-E)*X*(1-E))).trace.re := by
  let D := E - ((1-u : ℝ) : ℂ) • (1 : Matrix F F ℂ)
  have hd : Dᴴ = D := by
    simp only [D, conjTranspose_sub, he.eq, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hp := hx.mul_mul_conjTranspose_same D
  rw [hd] at hp
  have h := split_trace_nonneg hm hp
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add, ← mul_assoc u (1/u - 1), show u * (1/u - 1) = 1-u by field_simp]
  simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h ⊢
  linarith only [h]

theorem orbit_split (he : E.IsHermitian) (hx : X.PosSemidef)
    (hm : M.PosSemidef) (hm' : M ≤ 1) (hu : 0 < u) (hu' : u < 1) :
    (1-u) * (M*X).trace.re ≤ (M*(E*X*E)).trace.re +
      (1/u - 1) * ((1-E)*X*(1-E)).trace.re := by
  refine (split_with_effect he hx hm hu).trans ?_
  have h1 : 0 ≤ 1/u - 1 := sub_nonneg.mpr ((one_le_div hu).mpr hu'.le)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h1)
  have hp := hx.mul_mul_conjTranspose_same (1-E)
  rw [conjTranspose_sub, conjTranspose_one, he.eq] at hp
  have h := split_trace_nonneg (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hm')) hp
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

end QuantumCommon
