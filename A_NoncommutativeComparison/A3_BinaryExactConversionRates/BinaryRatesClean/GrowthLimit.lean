import ReadingConclusion

noncomputable section
namespace CongruentForms
open Real Filter JointGrid RegularBridge

theorem growth_rpow {x y D a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < D)
    (h : ∀ n : ℕ, 0 < n → (x^D)^n ≤ ((n:ℝ)+1)^a * (y^D)^n) : x ≤ y := by
  apply (rpow_le_rpow_iff hx hy hd).mp
  apply read_limit (rpow_nonneg hx _) (rpow_nonneg hy _)
  intro η hη
  obtain ⟨n,hn,loss⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (log_small (show 0 < 4*η by positivity) a)).exists
  have le : ((n:ℝ)+1)^a ≤ exp (η*n) := by
    rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1),exp_le_exp]
    linarith
  exact ⟨n,hn,(h n hn).trans
    (mul_le_mul_of_nonneg_right le (pow_nonneg (rpow_nonneg hy _) n))⟩

theorem growth_limit {x y D : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < D)
    (h : ∀ n : ℕ, 0 < n → (x^D)^n ≤ ((n:ℝ)+1)^k * (y^D)^n) : x ≤ y := by
  apply growth_rpow (a := (k:ℝ)) hx hy hd
  intro n hn
  rw [rpow_natCast]
  exact h n hn

end CongruentForms
#print axioms CongruentForms.growth_rpow
#print axioms CongruentForms.growth_limit
