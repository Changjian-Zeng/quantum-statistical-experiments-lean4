import SpectralReturn.Core

noncomputable section
namespace SpectralReturn.Harmonic
open Matrix
set_option maxHeartbeats 1000000

def ratio (x y : ℝ) : ℂ := ↑(x / (x+y) : ℝ)

theorem square_formula {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w z : ℂ) :
    x * ‖w-z‖^2 + y*‖z‖^2 =
    x*y/(x+y)*‖w‖^2 + (x+y)*‖z - ratio x y * w‖^2 := by
  by_cases h : x+y=0
  · have ex : x=0 := by linarith
    have ey : y=0 := by linarith
    simp [ex,ey]
  simp only [Complex.sq_norm, Complex.normSq_apply, ratio, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul,
    sub_zero, add_zero]
  field_simp
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def value (a b : Spec I) (t : ℝ) (Z : Matrix I I ℂ) : ℝ :=
  (trace (a.op * ((1-Z)*(1-Z)ᴴ))).re + t * (trace (b.op * (Zᴴ*Z))).re

def coeff (a b : Spec I) (Z : Matrix I I ℂ) : Matrix I I ℂ := a.Uᴴ * Z * b.U

theorem spectral_trace (a : Spec I) (Z : Matrix I I ℂ) :
    (trace (a.op * Z)).re = ∑ i, a.val i * ((a.Uᴴ * Z * a.U) i i).re := by
  simp only [Spec.op, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm a.U]
  simp only [Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Complex.re_sum, Complex.re_ofReal_mul]

theorem energy (a b : Spec I) (Z : Matrix I I ℂ) :
    (trace (a.op * (Z*Zᴴ))).re = ∑ i, ∑ j, a.val i * ‖coeff a b Z i j‖^2 := by
  rw [spectral_trace]
  have hz : a.Uᴴ * (Z*Zᴴ) * a.U = coeff a b Z * (coeff a b Z)ᴴ := by
    simp only [coeff, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b.U b.Uᴴ, b.right, Matrix.one_mul]
  rw [hz]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Finset.mul_sum]

theorem energy_right (a b : Spec I) (Z : Matrix I I ℂ) :
    (trace (b.op * (Zᴴ*Z))).re = ∑ i, ∑ j, b.val j * ‖coeff a b Z i j‖^2 := by
  have h := energy b a Zᴴ
  have h' : coeff b a Zᴴ = (coeff a b Z)ᴴ := by
    simp only [coeff, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [conjTranspose_conjTranspose, Finset.sum_comm, h'] at h
  simpa only [conjTranspose_apply, norm_star] using h

def optimum (a b : Spec I) (t : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => ratio (a.val i) (t*b.val j) * (a.Uᴴ*b.U) i j

theorem value_formula (a b : Spec I) {t : ℝ} (ht : 0 < t) (Z : Matrix I I ℂ) :
    value a b t Z = harm a b t +
    ∑ i, ∑ j, (a.val i+t*b.val j)*‖coeff a b Z i j - optimum a b t i j‖^2 := by
  have hw : coeff a b (1-Z) = a.Uᴴ*b.U - coeff a b Z := by
    simp only [coeff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [value, energy a b, energy_right a b, hw]
  simp only [Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, harm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc t]
  exact square_formula (a.nn i) (mul_nonneg ht.le (b.nn j)) _ _

theorem lower (a b : Spec I) {t : ℝ} (ht : 0 < t) (Z : Matrix I I ℂ) :
    harm a b t ≤ value a b t Z := by
  rw [value_formula a b ht]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (add_nonneg (a.nn i) (mul_nonneg ht.le (b.nn j))) (sq_nonneg _)

theorem attained (a b : Spec I) {t : ℝ} (ht : 0 < t) :
    ∃ Z, value a b t Z = harm a b t := by
  refine ⟨a.U * optimum a b t * b.Uᴴ, ?_⟩
  have hw : coeff a b (a.U * optimum a b t * b.Uᴴ) = optimum a b t := by
    simp only [coeff, Matrix.mul_assoc, b.left, Matrix.mul_one]
    rw [← Matrix.mul_assoc a.Uᴴ a.U, a.left, Matrix.one_mul]
  rw [value_formula a b ht, hw]
  simp

end SpectralReturn.Harmonic
