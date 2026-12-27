import AcoFMatch

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

theorem f_score [Nonempty I] {X : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m) (hp : (X false).PosDef)
    (ht : ∀ i, (X i).trace = 1) (hv : ∃ i, m i ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (FDiag m * X false).trace = (r:ℂ) := by
  let w := fun i => (X false i i).re
  have hw (i : I) : 0 < w i := (Complex.lt_def.mp (hp.diag_pos (i := i))).1
  have h0 : ∑ i, w i = 1 := by
    have h := congrArg Complex.re (ht false)
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,w,Complex.one_re] using h
  have h1 : ∑ i, m i * w i * m i = 1 := by
    have h := congrArg Complex.re (ht true)
    simpa only [hx,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Complex.re_sum,Complex.one_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_mul,sub_zero,w] using h
  refine ⟨∑ i, m i * w i,Finset.sum_pos (fun i _ => mul_pos (hm i) (hw i))
    Finset.univ_nonempty,?_,?_⟩
  · have h : 0 < ∑ i, (w i + m i*w i*m i - 2*(m i*w i)) := by
      apply Finset.sum_pos'
      · intro i _
        nlinarith [mul_nonneg (hw i).le (sq_nonneg (m i-1))]
      obtain ⟨i,hi⟩ := hv
      exact ⟨i,mem_univ _,by nlinarith [mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))]⟩
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,h0,h1,← Finset.mul_sum] at h
    linarith
  rw [Matrix.trace,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.diagonal_mul,Complex.ofReal_mul]
  have h : X false i i = (w i:ℂ) :=
    Complex.ext rfl (Complex.le_def.mp (hp.diag_pos (i := i)).le).2.symm
  rw [h]

end ArithmeticCriticalObstruction
