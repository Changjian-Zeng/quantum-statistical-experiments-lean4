import LeastDistance
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

open Real Filter Topology

def meanCell (a b s : ℝ) := a ^ s * b ^ (1-s)

theorem log_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    log (meanCell a b s) = s * log a + (1-s) * log b := by
  rw [meanCell,log_mul (rpow_pos_of_pos ha _).ne' (rpow_pos_of_pos hb _).ne',
    log_rpow ha,log_rpow hb]

theorem mean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) : 0 < meanCell a b s :=
  mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)

theorem point_window {a b s d t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hs' : s < 1) (hd : 0 < d) (ht : 0 ≤ t) :
    meanCell a b s ≤ exp t * min a b +
      exp (-d*t) * meanCell a b (s+d) + exp (-d*t) * meanCell a b (s-d) := by
  have l : 0 ≤ exp t * min a b := mul_nonneg (exp_pos _).le (le_min ha.le hb.le)
  have r (z) := (mul_pos (exp_pos (-d*t)) (mean_pos ha hb z)).le
  by_cases h : t ≤ log a - log b
  · have e : meanCell a b s ≤ exp (-d*t) * meanCell a b (s+d) := by
      rw [← log_le_log_iff (mean_pos ha hb _) (mul_pos (exp_pos _) (mean_pos ha hb _)),
        log_mul (exp_pos _).ne' (mean_pos ha hb _).ne', log_exp,log_mean ha hb,log_mean ha hb]
      nlinarith [mul_le_mul_of_nonneg_left h hd.le]
    linarith [r (s-d)]
  by_cases g : t ≤ log b - log a
  · have e : meanCell a b s ≤ exp (-d*t) * meanCell a b (s-d) := by
      rw [← log_le_log_iff (mean_pos ha hb _) (mul_pos (exp_pos _) (mean_pos ha hb _)),
        log_mul (exp_pos _).ne' (mean_pos ha hb _).ne', log_exp,log_mean ha hb,log_mean ha hb]
      nlinarith [mul_le_mul_of_nonneg_left g hd.le]
    linarith [r (s+d)]
  have e : meanCell a b s ≤ exp t * min a b := by
    rw [← log_le_log_iff (mean_pos ha hb _) (mul_pos (exp_pos _) (lt_min ha hb)),
      log_mul (exp_pos _).ne' (lt_min ha hb).ne', log_exp,log_mean ha hb]
    rcases le_total a b with u|u
    · rw [min_eq_left u]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge g) (sub_nonneg.mpr hs'.le)]
    · rw [min_eq_right u]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hs.le]
  linarith [r (s+d), r (s-d)]

def moment (a b : H → ℝ) (s : ℝ) := ∑ x, tilt a b s x

def prodLaw (a : H → ℝ) (n : ℕ) (x : Fin n → H) := ∏ i, a (x i)

omit [DecidableEq H] in
theorem power_moment {a b : H → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (n : ℕ) (s : ℝ) : ∑ x, meanCell (prodLaw a n x) (prodLaw b n x) s = moment a b s ^ n := by
  rw [moment,Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold meanCell prodLaw tilt
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ _ (fun i _ => (ha (x i)).le),
    Real.finsetProd_rpow _ _ (fun i _ => (hb (x i)).le)]

end MultipleDecisions
