import EstimateSquares
noncomputable section
namespace LieMemory
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def basisMatrix (U : Matrix ι ι ℂ) (a : ι → ℝ) :=
  U * diagonal (fun i => (a i : ℂ)) * Uᴴ

def changeBasis (U V X : Matrix ι ι ℂ) := Uᴴ * X * V

def dotRe (z w : ℂ) := (z * star w).re

theorem dotRe_sq (z : ℂ) : dotRe z z = ‖z‖^2 := by
  simp [dotRe,Complex.sq_norm,Complex.normSq_apply]

theorem matrix_pairing (a : ι → ℝ) (X Y : Matrix ι ι ℂ) :
    ((diagonal (fun i => (a i : ℂ))) * X * Yᴴ).trace.re =
      ∑ i, ∑ j, a i * dotRe (X i j) (Y i j) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,diagonal_mul]
  simp [dotRe,Matrix.mul_apply,Complex.re_sum,Finset.mul_sum]

theorem rotated_pairing {U V : Matrix ι ι ℂ} (v : V * Vᴴ = 1)
    (a : ι → ℝ) (X Y : Matrix ι ι ℂ) :
    evaluation (basisMatrix U a) (X * Yᴴ) =
      ∑ i, ∑ j, a i * dotRe (changeBasis U V X i j) (changeBasis U V Y i j) := by
  rw [← matrix_pairing, evaluation,basisMatrix,changeBasis,changeBasis,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ,v,Matrix.one_mul,trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem rotated_first {U V : Matrix ι ι ℂ} (v : V * Vᴴ = 1)
    (a : ι → ℝ) (X : Matrix ι ι ℂ) :
    evaluation (basisMatrix U a) X =
      ∑ i, ∑ j, a i * dotRe (changeBasis U V X i j) ((Uᴴ * V) i j) := by
  simpa only [changeBasis,conjTranspose_one,Matrix.mul_one] using
    rotated_pairing (U := U) v a X 1

theorem rotated_second {U V : Matrix ι ι ℂ} (v : V * Vᴴ = 1)
    (a : ι → ℝ) {X : Matrix ι ι ℂ} (hx : X.IsHermitian) :
    evaluation (basisMatrix U a) (X * X) =
      ∑ i, ∑ j, a i * ‖changeBasis U V X i j‖^2 := by
  simpa only [hx.eq,dotRe_sq] using rotated_pairing (U := U) v a X X

theorem rotated_other {U V : Matrix ι ι ℂ} (u : U * Uᴴ = 1)
    (b : ι → ℝ) {X : Matrix ι ι ℂ} (hx : X.IsHermitian) :
    evaluation (basisMatrix V b) (X * X) =
      ∑ i, ∑ j, b j * ‖changeBasis U V X i j‖^2 := by
  have h : changeBasis V U X = (changeBasis U V X)ᴴ := by
    rw [changeBasis,changeBasis,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hx.eq,Matrix.mul_assoc]
  rw [rotated_second u b hx,h,Finset.sum_comm]
  simp

theorem scalar_square {a d : ℝ} (hd : 0 < d) (x y : ℝ) :
    2 * a * x * y - d * x^2 ≤ y^2 * (a^2/d) := by
  rw [← mul_div_assoc,le_div_iff₀ hd]
  nlinarith [sq_nonneg (d*x-a*y)]

theorem scalar_complex {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (X Y : ℂ) :
    2 * (a * dotRe X Y) - t * (a * ‖X‖^2) - (1-t) * (b * ‖X‖^2) ≤
      ‖Y‖^2 * fraction a b t := by
  have h : 0 < mixture a b t := add_pos_of_nonneg_of_pos
    (mul_nonneg ht.1.le ha) (mul_pos (sub_pos.mpr ht.2) hb)
  have c := add_le_add (scalar_square (a := a) h X.re Y.re)
    (scalar_square (a := a) h X.im Y.im)
  simp only [dotRe,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply,fraction,mixture]
  unfold mixture at c
  linarith

def spectralWeights (U V : Matrix ι ι ℂ) (ij : ι × ι) := ‖(Uᴴ * V) ij.1 ij.2‖^2

theorem spectral_mass {U V : Matrix ι ι ℂ} (v : V * Vᴴ = 1) (a : ι → ℝ) :
    (basisMatrix U a).trace.re = ∑ ij, spectralWeights U V ij * a ij.1 := by
  have h := rotated_first (U := U) v a 1
  simp only [evaluation,changeBasis,Matrix.mul_one,dotRe_sq] at h
  rw [h,Fintype.sum_prod_type]
  simp [spectralWeights,mul_comm]

theorem spectral_upper {U V : Matrix ι ι ℂ} (u : U * Uᴴ = 1) (v : V * Vᴴ = 1)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) {X : Matrix ι ι ℂ} (hx : X.IsHermitian) :
    quadraticValue (basisMatrix U a) (basisMatrix V b) X t ≤
      meanFraction (spectralWeights U V) (fun ij => a ij.1) (fun ij => b ij.2) t := by
  rw [quadraticValue,rotated_first v a,rotated_second v a hx,rotated_other u b hx,
    meanFraction,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    scalar_complex (ha i) (hb j) ht _ _

end LieMemory
