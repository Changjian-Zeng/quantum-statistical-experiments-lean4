import Tensor

/-! Evaluation of the parallel sum in simultaneous congruence
coordinates. Trace weights are the squared norms of the columns,
without any orthogonality assumption on those columns. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem parallel_diagonal {A B V : QCert.Sq I} {d : I → ℝ}
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ha : A = V * Vᴴ) (hb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    (A⁻¹+B⁻¹)⁻¹ = V * diagonal (fun i => ((d i / (1+d i) : ℝ) : ℂ)) * Vᴴ := by
  let D := diagonal (fun i => (d i : ℂ))
  let U := diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))
  let E := diagonal (fun i => ((d i / (1+d i) : ℝ) : ℂ))
  have hdu : D * U = 1 := by
    unfold D U
    rw [diagonal_mul_diagonal]
    have he : (fun i => (d i : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) = fun _ : I => (1 : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hd i).ne', Complex.ofReal_one]
    rw [he, diagonal_one]
  have hue : ((1 : QCert.Sq I) + U) * E = 1 := by
    have he : (fun i => (1 + (((d i)⁻¹ : ℝ) : ℂ)) * ((d i / (1+d i) : ℝ) : ℂ)) =
        fun _ : I => (1 : ℂ) := by
      funext i
      have h : (1 + (d i)⁻¹) * (d i / (1+d i)) = 1 := by
        have hi := hd i
        field_simp
        ring
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, h]
    unfold U E
    rw [← diagonal_one, diagonal_add, diagonal_mul_diagonal, he]
  have hvi := V.isUnit_iff_isUnit_det.mp hv
  have h₁ := Matrix.nonsing_inv_mul V hvi
  have h₂ := Matrix.mul_nonsing_inv V hvi
  let W := (V⁻¹)ᴴ
  have h₃ : Vᴴ * W = 1 := by
    rw [show W = (V⁻¹)ᴴ from rfl, ← conjTranspose_mul, h₁, conjTranspose_one]
  have h₄ : W * Vᴴ = 1 := by
    rw [show W = (V⁻¹)ᴴ from rfl, ← conjTranspose_mul, h₂, conjTranspose_one]
  have hA : A⁻¹ = W * V⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [ha, ← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ W, h₃, Matrix.mul_one, h₂]
  have hB : B⁻¹ = W * U * V⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change B * (W * U * V⁻¹) = 1
    have hb' : B = V * D * Vᴴ := hb
    rw [hb', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (V * D) Vᴴ W,
      h₃, Matrix.mul_one, Matrix.mul_assoc V D U, hdu, Matrix.mul_one, h₂]
  have hsum : (A⁻¹ + B⁻¹) * V = W * (1 + U) := by
    rw [hA,hB,Matrix.add_mul, Matrix.mul_assoc W, h₁, Matrix.mul_one,
      Matrix.mul_assoc (W*U), h₁, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  change (A⁻¹ + B⁻¹) * (V * E * Vᴴ) = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsum,
    Matrix.mul_assoc W (1+U) E, hue, Matrix.mul_one, h₄]

theorem trace_congruence (V : QCert.Sq I) (d : I → ℝ) :
    (V * diagonal (fun i => (d i : ℂ)) * Vᴴ).trace.re =
      ∑ i, ((Vᴴ * V) i i).re * d i := by
  rw [trace_mul_cycle]
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum]

end QuantumCommon
