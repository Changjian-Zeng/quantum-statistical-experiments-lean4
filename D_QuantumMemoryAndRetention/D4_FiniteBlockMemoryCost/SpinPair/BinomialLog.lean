import FactorialRemainder

noncomputable section
namespace BinomialRatio
open FactorialRemainder

def normFactor (h i j : ℕ) : ℝ := Real.sqrt ((h.choose j : ℝ) / (h.choose i : ℝ))

theorem choose_positive {h i : ℕ} (hi : i ≤ h) : 0 < (h.choose i : ℝ) := by
  exact_mod_cast Nat.choose_pos hi

theorem norm_positive {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    0 < normFactor h i j :=
  Real.sqrt_pos.mpr (div_pos (choose_positive hj) (choose_positive hi))

theorem log_choose {h i : ℕ} (hi : i ≤ h) :
    Real.log (h.choose i : ℝ) =
    Real.log (h.factorial : ℝ) - Real.log (i.factorial : ℝ) - Real.log ((h-i).factorial : ℝ) := by
  have eq : (h.choose i : ℝ) * (i.factorial : ℝ) * ((h-i).factorial : ℝ) = h.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have p := choose_positive hi
  have q : 0 < (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos
  have r : 0 < ((h-i).factorial : ℝ) := by exact_mod_cast (h-i).factorial_pos
  rw [← eq,Real.log_mul (by positivity) r.ne',Real.log_mul p.ne' q.ne']
  ring

theorem log_norm {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    Real.log (normFactor h i j) =
      (Real.log (i.factorial : ℝ) + Real.log ((h-i).factorial : ℝ) -
        Real.log (j.factorial : ℝ) - Real.log ((h-j).factorial : ℝ))/2 := by
  have p := choose_positive hi
  have q := choose_positive hj
  rw [normFactor,Real.log_sqrt (by positivity),Real.log_div q.ne' p.ne',
    log_choose hj,log_choose hi]
  ring

end BinomialRatio