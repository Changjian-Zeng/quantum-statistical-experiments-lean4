import QuantumCommon.AltQuad

/-! Hermitian coefficients of a real affine functional on complex matrices. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
set_option maxHeartbeats 1200000

variable {I : Type} [DecidableEq I]

def altQuadCoeff (f : Sq I → ℝ) : Sq I :=
  Matrix.of fun i j => ((f (Matrix.single j i 1) - f 0 : ℝ) : ℂ) -
    ((f (Matrix.single j i Complex.I) - f 0 : ℝ) : ℂ) * Complex.I

def altQuadHerm (f : Sq I → ℝ) : Sq I :=
  ((1/2:ℝ):ℂ) • (altQuadCoeff f + (altQuadCoeff f)ᴴ)

theorem altQuadHerm_hermitian (f : Sq I → ℝ) : (altQuadHerm f).IsHermitian := by
  rw [altQuadHerm, IsHermitian, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

variable [Fintype I]

theorem altQuadCoeff_eq (f : Sq I → ℝ)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x+b*f y)
    (C : Sq I) : f C = f 0 + (altQuadCoeff f * C).trace.re := by
  have hs (a : ℝ) (x : Sq I) : f (a • x) - f 0 = a * (f x - f 0) := by
    have h := hf x 0 a (1-a) (by ring)
    rw [smul_zero, add_zero] at h
    rw [h]
    ring
  let g : Sq I →ₗ[ℝ] ℝ :=
    { toFun := fun x => f x - f 0
      map_smul' := fun a x => hs a x
      map_add' := by
        intro x y
        have h := hs (1/2) (x+y)
        rw [smul_add, hf x y _ _ (by norm_num)] at h
        linarith only [h] }
  have he (i j : I) (z : ℂ) :
      g (Matrix.single j i z) = (altQuadCoeff f i j * z).re := by
    have hd : Matrix.single j i z =
        z.re • Matrix.single j i (1:ℂ) + z.im • Matrix.single j i Complex.I := by
      ext a b : 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
      split
      · rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      · simp
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, altQuadCoeff, Matrix.of_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hx : (∑ i, ∑ j, Matrix.single j i (C j i)) = C := by
    ext a b : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  calc
    f C = f 0 + g C := by change f C = f 0 + (f C - f 0); ring
    _ = f 0 + g (∑ i, ∑ j, Matrix.single j i (C j i)) := by rw [hx]
    _ = _ := by simp only [map_sum, he, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum]

theorem altQuadHerm_eq (f : Sq I → ℝ)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x+b*f y)
    (C : Sq I) (hC : C.IsHermitian) :
    f C = f 0 + (altQuadHerm f * C).trace.re := by
  have h : ((altQuadCoeff f)ᴴ * C).trace = star (altQuadCoeff f * C).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hC.eq, trace_mul_comm]
  rw [altQuadCoeff_eq f hf C, altQuadHerm, Matrix.smul_mul, Matrix.add_mul, trace_smul,
    trace_add, smul_eq_mul, h, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def,
    Complex.conj_re]
  ring

end QuantumCommon
