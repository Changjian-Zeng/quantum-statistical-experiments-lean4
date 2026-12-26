import TiltSpace

noncomputable section
namespace CircleLimits
open CongruentForms Real

variable {L : Type} [Fintype L] {c s y : L → ℝ} {k C : ℝ}

theorem tilt_weight (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i) (hc : 0 < C)
    (m : ℕ) (hs : ∀ i, 0 ≤ s i) (le : ∀ i, s i ≤ C * (exp (y i - k))^m) :
    weightFactor c s ≤ C * exp (slope (degreePart c) y - k)^m := by
  obtain ⟨p, one⟩ := degree_parts hn hd
  let u := fun i => exp (y i - k)
  have hu (i) : 0 < u i := exp_pos _
  have a : weightFactor c u = exp (slope (degreePart c) y - k) := by
    rw [weight_exp c hu, slope]
    simp only [u, log_exp, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, one, mul_one]
    simp only [mul_comm]
  calc
    _ ≤ weightFactor c (fun i => C * u i ^ m) :=
      Finset.prod_le_prod₀ (fun i _ => rpow_nonneg (hs i) _)
        (fun i _ => rpow_le_rpow (hs i) (le i) (p i))
    _ = _ := by
      rw [weight_scale hd hc (fun i => pow_pos (hu i) m), weight_pow c hu, a]

end CircleLimits

#print axioms CircleLimits.tilt_weight
