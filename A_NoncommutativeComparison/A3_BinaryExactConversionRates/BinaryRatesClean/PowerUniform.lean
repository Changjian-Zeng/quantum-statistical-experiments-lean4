import StaticClosure

noncomputable section

namespace SphereMoments

open Matrix CircleLimits

variable {D : Type} {B : (D → ℂ) → ℝ}

def weightPower (B : (D → ℂ) → ℝ) (t : ℝ) (z : D → ℂ) : ℝ := B z ^ t

theorem power_cont (b : Continuous B) {t : ℝ} (h : 0 ≤ t) :
    Continuous (weightPower B t) :=
  b.rpow_const (fun _ => Or.inr h)

variable [Fintype D]

theorem power_pos (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (t : ℝ) (z : D → ℂ)
    (v : star z ⬝ᵥ z = 1) : 0 < weightPower B t z :=
  Real.rpow_pos_of_pos (p z v) t

theorem power_close (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    {K : ℝ} (k : ∀ z, star z ⬝ᵥ z = 1 → |Real.log (B z)| ≤ K)
    (m : ℕ) {t : ℝ} (h : t ≤ 1) :
    WeightClose B (weightPower B t) m (Real.exp (K * m * (1 - t))) := by
  intro z v
  have q := p z v
  have u := mul_le_mul_of_nonneg_right (abs_le.mp (k z v)).2
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h))
  have l := mul_le_mul_of_nonneg_right (abs_le.mp (k z v)).1
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h))
  rw [weightPower, ← Real.rpow_mul_natCast q.le, ← Real.rpow_natCast,
    Real.rpow_def_of_pos q, Real.rpow_def_of_pos q]
  simp only [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  constructor <;> linarith

theorem power_uniform [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (m : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, WeightClose B (weightPower B t) m r := by
  obtain ⟨K, bound⟩ := unit_bound (F := fun z => Real.log (B z))
    (fun z v => b.continuousAt.log (p z v).ne')
  have k (z) (v : star z ⬝ᵥ z = 1) : |Real.log (B z)| ≤ |K| :=
    (show |Real.log (B z)| ≤ K by simpa using bound z v).trans (le_abs_self _)
  refine ⟨Real.exp (|K| * m), (Real.exp_pos _).le, ?_⟩
  intro t ht z v
  have r : Real.exp (|K| * m * (1 - t)) ≤ Real.exp (|K| * m) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (sub_le_self _ ht.1))
  obtain ⟨l, u⟩ := power_close p k m ht.2 z v
  exact ⟨l.trans (mul_le_mul_of_nonneg_right r
    (inv_nonneg.mpr (pow_nonneg (power_pos p t z v).le m))),
    u.trans (mul_le_mul_of_nonneg_right r (inv_nonneg.mpr (pow_nonneg (p z v).le m)))⟩

end SphereMoments

#print axioms SphereMoments.weightPower
#print axioms SphereMoments.power_cont
#print axioms SphereMoments.power_pos
#print axioms SphereMoments.power_close
#print axioms SphereMoments.power_uniform
