import SpectralReturn.FidelBasis

noncomputable section
namespace SpectralReturn
open Real Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Entries

theorem rows {U : Matrix I I ℂ} (h : U * Uᴴ = 1) (i : I) : ∑ j, ‖U i j‖^2 = 1 := by
  have e := congrArg (fun A : Matrix I I ℂ => (A i i).re) h
  simpa only [Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re,one_apply_eq,Complex.one_re] using e

theorem cols {U : Matrix I I ℂ} (h : Uᴴ * U = 1) (j : I) : ∑ i, ‖U i j‖^2 = 1 := by
  simpa only [conjTranspose_apply,norm_star] using
    rows (U := Uᴴ) (by rw [conjTranspose_conjTranspose,h]) j

theorem total (a b : Spec I) (ha : IsQuantumState a.op) (hb : IsQuantumState b.op)
    {U : Matrix I I ℂ} (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) :
    (∑ i, ∑ j, (a.val i+b.val j) * ‖U i j‖^2) = 2 := by
  simp only [add_mul,Finset.sum_add_distrib]
  have p : (∑ i, ∑ j, a.val i * ‖U i j‖^2) = 1 := by
    simp only [← Finset.mul_sum,rows hr,mul_one,a.total ha]
  have q : (∑ i, ∑ j, b.val j * ‖U i j‖^2) = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,cols hl,mul_one,b.total hb]
  rw [p,q]
  norm_num

theorem one_side {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : r < log x - log y) :
    √x * √y ≤ exp (-(r/2)) * x := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx]
  rcases hy.eq_or_lt with hy|hy
  · simpa [← hy] using mul_nonneg (exp_pos (-(r/2))).le hx.le
  have lt : √y < exp (-(r/2)) * √x := by
    rw [← exp_log (sqrt_pos.mpr hy),← exp_log (sqrt_pos.mpr hx),← exp_add,exp_lt_exp,
      log_sqrt hx.le,log_sqrt hy.le]
    linarith
  simpa only [mul_left_comm (√x),mul_self_sqrt hx.le] using
    mul_le_mul_of_nonneg_left lt.le (sqrt_nonneg x)

theorem both_sides {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : r < |log x - log y|) :
    √x * √y ≤ exp (-(r/2)) * (x+y) := by
  rw [mul_add]
  rcases lt_abs.mp h with p|p
  · exact (one_side hx hy p).trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hy))
  rw [mul_comm (√x)]
  exact (one_side hy hx (by linarith)).trans
    (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le hx))

end Entries

theorem tails (a b : Spec I) (ha : IsQuantumState a.op) (hb : IsQuantumState b.op) (r : ℝ) :
    (∑ i, ∑ j, if r < |posn a b i j| then wt a b i j else 0) ≤ 2 * exp (-(r/2)) := by
  have hl : (a.Uᴴ*b.U)ᴴ * (a.Uᴴ*b.U) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc a.U,
      a.right,Matrix.one_mul,b.left]
  have hr : (a.Uᴴ*b.U) * (a.Uᴴ*b.U)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc b.U,
      b.right,Matrix.one_mul,a.left]
  conv_rhs =>
    lhs
    rw [← Entries.total a b ha hb hl hr]
  rw [mul_comm _ (exp _)]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i h
    rw [wt,← mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_right (Entries.both_sides (r:=r) (a.nn i) (b.nn j) h) (sq_nonneg _)
  exact mul_nonneg (exp_pos _).le (mul_nonneg (add_nonneg (a.nn i) (b.nn j)) (sq_nonneg _))

end SpectralReturn
