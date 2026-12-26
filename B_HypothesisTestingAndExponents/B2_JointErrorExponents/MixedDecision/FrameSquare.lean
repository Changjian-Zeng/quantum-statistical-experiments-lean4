import FrameSpan

noncomputable section
namespace MultipleDecisions
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [Fintype J]
variable {F : Matrix H J ℂ} {P : Matrix H H ℂ}

theorem frame_cross (h : FrameSpan F P) :
    P * (F*Fᴴ) = F*Fᴴ ∧ F*Fᴴ * P = F*Fᴴ := by
  have e : P * (F*Fᴴ) = F*Fᴴ := by rw [← Matrix.mul_assoc,h.fixes]
  have v := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.hermitian.eq] at v
  exact ⟨e,v⟩

theorem frame_hs_sum (X : Matrix H J ℂ) :
    (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [trace_mul_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem frame_error_hermitian (h : FrameSpan F P) : (P - F * Fᴴ).IsHermitian :=
  h.hermitian.sub (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian

variable [DecidableEq J] [DecidableEq H]

theorem frame_square_bound (h : FrameSpan F P) :
    ((P - F * Fᴴ)^2).trace.re ≤ ((1 - Fᴴ * F)^2).trace.re := by
  obtain ⟨Q,g,r⟩ := frame_span_exists F
  rw [g.unique h] at r
  have a : (F*Fᴴ*(F*Fᴴ)).trace = (Fᴴ*F*(Fᴴ*F)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [sq,sq,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_sub,h.square,(frame_cross h).1,(frame_cross h).2,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_one]
  simp only [trace_sub,a,trace_mul_comm F Fᴴ,Complex.sub_re,trace_one,Complex.natCast_re]
  linarith

theorem frame_sum_bound (h : FrameSpan F P) :
    (∑ i, ∑ j, ‖(P - F * Fᴴ) i j‖ ^ 2) ≤
      ∑ i, ∑ j, ‖((1: Matrix J J ℂ) - Fᴴ * F) i j‖ ^ 2 := by
  have hv : (1 - Fᴴ * F).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian
  rw [← frame_hs_sum,← frame_hs_sum,(frame_error_hermitian h).eq,hv.eq,← sq,← sq]
  exact frame_square_bound h

end MultipleDecisions
