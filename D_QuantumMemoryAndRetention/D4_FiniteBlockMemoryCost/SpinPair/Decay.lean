import Spacing

noncomputable section
namespace GroupWidth
open Finset GroupDifference

def step (c d N : ℝ) (p : ℕ) : ℝ := (c*d)^2*p/(8*N)

def majorant (h : ℝ) (j : ℕ) : ℝ := 1/(1+h*j)^2

theorem majorant_nonneg {h : ℝ} (j : ℕ) : 0 ≤ majorant h j := by
  unfold majorant
  positivity

theorem majorant_bound {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∑ j : Fin m, majorant h j ≤ 1+1/h := by
  cases m with
  | zero => simp; positivity
  | succ m =>
    let f := fun j : ℕ => (1 / h) / (1+h*j)
    have t (j : Fin m) : majorant h j.succ ≤ f j - f (j.val+1) := by
      have a : 0 < 1+h*j.val := by positivity
      have b : 0 < 1+h*(j.val+1:ℝ) := by positivity
      unfold majorant f
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ 1 / ((1+h*j.val) * (1+h*(j.val+1:ℝ))) := by
          apply one_div_le_one_div_of_le (mul_pos a b)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith) b.le
        _ = _ := by field_simp; ring
    rw [Fin.sum_univ_succ]
    have hsum := sum_le_sum (s := univ) (fun j _ => t j)
    rw [finite_difference] at hsum
    have nonneg : 0 ≤ f m := by unfold f; positivity
    have first : majorant h 0 = 1 := by simp [majorant]
    have start : f 0 = 1/h := by simp [f]
    rw [Fin.val_zero,first]
    exact add_le_add le_rfl (hsum.trans ((sub_le_self _ nonneg).trans start.le))

theorem step_pos {c d N : ℝ} {p : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (hp : 0 < p) : 0 < step c d N p := by
  unfold step
  positivity

theorem exp_bound {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1/(1+x^2/8)^2 := by
  have h : 1 + x^2/8 ≤ Real.exp (x/2) := by
    linarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ x/2 by positivity)]
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by
    rw [pow_two,← Real.exp_add,show x/2+x/2=x by ring])

theorem decay_bound {c d N : ℝ} {i j p : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hn : 0 < N) (hp : 0 < p) (l : j*p ≤ i) :
    Real.exp (-(c*d*Real.sqrt (i/N))) ≤ majorant (step c d N p) j := by
  have pos := step_pos hc hd hn hp
  refine (exp_bound (by positivity)).trans ?_
  unfold majorant
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = (c*d)^2 * ((j:ℝ)*p/N) / 8 := by unfold step; ring
    _ ≤ _ := by
      have ll : (j:ℝ)*p ≤ i := by exact_mod_cast l
      gcongr

end GroupWidth
