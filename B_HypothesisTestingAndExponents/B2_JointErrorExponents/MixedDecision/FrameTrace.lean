import FrameSquare

noncomputable section
namespace MultipleDecisions
open Matrix Real
open scoped MatrixOrder ComplexOrder
variable {H J : Type} [Fintype H] [Fintype J]

theorem frame_trace_cauchy (X Y : Matrix H J ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ √(Xᴴ * X).trace.re * √(Yᴴ * Y).trace.re := by
  let f := fun p : H × J => ‖X p.1 p.2‖
  let g := fun p : H × J => ‖Y p.1 p.2‖
  rw [frame_hs_sum,frame_hs_sum]
  have h : (Xᴴ * Y).trace = ∑ p : H × J, star (X p.1 p.2) * Y p.1 p.2 := by
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_star]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ f g).trans_eq ?_
  simp only [Fintype.sum_prod_type,f,g]

variable [DecidableEq H] {A E : Matrix H H ℂ} {a : ℝ}

omit [Fintype J] in
theorem frame_square_cap (ha : A.PosSemidef) (cap : (a • (1:Matrix H H ℂ) - A).PosSemidef) :
    (a^2 • (1:Matrix H H ℂ) - A * A).PosSemidef := by
  let C := a • (1:Matrix H H ℂ)
  have hC : 0 ≤ C := le_trans ha.nonneg (sub_nonneg.mp cap.nonneg)
  have u : Commute C A := (Commute.one_left A).smul_left a
  have h : Commute (C-A) (C+A) :=
    ((Commute.refl C).sub_left u.symm).add_right (u.sub_left (Commute.refl A))
  have r := Commute.mul_nonneg cap.nonneg (add_nonneg hC ha.nonneg) h
  have e : (C-A)*(C+A) = a^2 • (1:Matrix H H ℂ) - A*A := by
    rw [sub_mul,mul_add,mul_add,u.eq]
    have f : C * C = a^2 • (1:Matrix H H ℂ) := by
      simp [C,sq,smul_smul]
    rw [f]
    abel
  rw [← e]
  exact Matrix.nonneg_iff_posSemidef.mp r

omit [Fintype J] in
theorem frame_trace_cap (ha : A.PosSemidef) (cap : (a • (1:Matrix H H ℂ) - A).PosSemidef)
    (he : E.PosSemidef) (eff : (1-E).PosSemidef) :
    ((A*E)ᴴ*(A*E)).trace.re ≤ a^2 * (Fintype.card H : ℝ) := by
  have u := (Complex.nonneg_iff.mp
    ((frame_square_cap ha cap).conjTranspose_mul_mul_same E).trace_nonneg).1
  have v := frame_square_cap he (a := 1) (by simpa)
  have t := (Complex.nonneg_iff.mp v.trace_nonneg).1
  rw [one_pow,one_smul,trace_sub,trace_one,Complex.sub_re,Complex.natCast_re] at t
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,he.isHermitian.eq] at u
  rw [conjTranspose_mul,he.isHermitian.eq,ha.isHermitian.eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc E A A]
  exact (sub_nonneg.mp u).trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp t) (sq_nonneg _))

omit [Fintype J] in
theorem frame_effect (D : Matrix H H ℂ)
    (h : 0 ≤ a) (ha : A.PosSemidef) (cap : (a • (1:Matrix H H ℂ) - A).PosSemidef)
    (he : E.PosSemidef) (eff : (1-E).PosSemidef) :
    ‖(E * A * D).trace‖ ≤ a * √(Fintype.card H : ℝ) * √(Dᴴ * D).trace.re := by
  have z := frame_trace_cauchy (A*E) D
  rw [show (A*E)ᴴ * D = E * A * D by
    rw [conjTranspose_mul,he.isHermitian.eq,ha.isHermitian.eq]] at z
  refine z.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt (frame_trace_cap ha cap he eff)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h]

end MultipleDecisions
