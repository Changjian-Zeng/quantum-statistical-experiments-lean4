import KroneckerSums

noncomputable section
namespace JointPowers
open Matrix NormedSpace JointOrdered JointTransport
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def copies (A : Sq I) (n : ℕ) : Sq (Fin n → I) :=
  Matrix.of fun x y => ∏ t : Fin n, A (x t) (y t)

omit [Fintype I] in
theorem copies_zero (A : Sq I) : copies A 0 = 1 := by
  ext x y
  have h : x = y := Subsingleton.elim _ _
  rw [h, Matrix.one_apply_eq]
  simp [copies]

theorem copies_succ (A : Sq I) (n : ℕ) :
    copies A (n + 1) = join I n (A ⊗ₖ copies A n) := by
  ext x y
  rw [copies, Matrix.of_apply, Fin.prod_univ_succ]
  rfl

theorem copies_mul (A B : Sq I) (n : ℕ) : copies (A * B) n = copies A n * copies B n := by
  induction n with
  | zero => simp only [copies_zero, Matrix.one_mul]
  | succ n ih =>
    rw [copies_succ, ih, mul_kronecker_mul, map_mul, copies_succ, copies_succ]

theorem copies_trace (A : Sq I) (n : ℕ) : (copies A n).trace = A.trace ^ n := by
  induction n with
  | zero => rw [copies_zero, trace_one, pow_zero]; simp
  | succ n ih =>
    have tr (M : Sq (I × (Fin n → I))) : (join I n M).trace = M.trace := by
      exact (Fin.consEquiv fun _ : Fin (n + 1) => I).symm.sum_comp
        (fun x => M x x)
    rw [copies_succ, tr, trace_kronecker, ih, pow_succ']

theorem exp_lift (A : Sq I) (n : ℕ) :
    exp (liftSum A n) = copies (exp A) n := by
  induction n with
  | zero => rw [liftSum, NormedSpace.exp_zero, copies_zero]
  | succ n ih =>
    have h (M : Sq (I × (Fin n → I))) : exp (join I n M) = join I n (exp M) :=
      exp_hom (join I n).toAlgEquiv.toAlgHom M
    rw [liftSum, h, split_exp, ih, copies_succ]

theorem row_lift (C H A : Sq I) (n : ℕ) :
    row (liftSum C n) (liftSum H n) (liftSum A n) = copies (row C H A) n := by
  simp only [JointTransport.row, ← lift_real, exp_lift, copies_mul]

theorem exp_real_trace {A : Sq I} (h : A.IsHermitian) :
    (exp A).trace = ((exp A).trace.re : ℂ) := by
  have he := congrArg Matrix.trace h.exp.eq
  rw [trace_conjTranspose, Complex.star_def] at he
  have z := congrArg Complex.im he
  rw [Complex.conj_im] at z
  apply Complex.ext
  · rw [Complex.ofReal_re]
  rw [Complex.ofReal_im]
  linarith

theorem log_lift {C X : Sq I} (hc : C.IsHermitian) (hx : X.IsHermitian) (n : ℕ) :
    Real.log (exp (liftSum C n + liftSum X n)).trace.re =
      (n : ℝ) * Real.log (exp (C + X)).trace.re := by
  rw [← lift_add, exp_lift, copies_trace, exp_real_trace (hc.add hx), ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re, Real.log_pow]

end JointPowers