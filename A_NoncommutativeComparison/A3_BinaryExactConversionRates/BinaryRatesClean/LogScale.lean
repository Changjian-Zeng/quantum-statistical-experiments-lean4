import FieldLinear

noncomputable section

namespace SphereCalculus

open Matrix MvPolynomial SphereMoments CircleLimits

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

theorem log_close (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (m : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Poly D,
      (∀ z, star z ⬝ᵥ z = 1 → |(ev z P).re - Real.log (B z)| ≤ δ) →
      WeightClose B (realWeight P) m r := by
  let δ := Real.log r / ((m : ℝ) + 1)
  have hd : 0 < δ := div_pos (Real.log_pos hr) (by positivity)
  have bound : (m : ℝ) * δ ≤ Real.log r := by
    have e : δ * ((m : ℝ) + 1) = Real.log r := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨δ, hd, ?_⟩
  intro P h z v
  have diff : |(m : ℝ) * ((ev z P).re - Real.log (B z))| ≤ Real.log r := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left (h z v) (Nat.cast_nonneg m)).trans bound
  rw [realWeight, ← Real.exp_log (p z v), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_log (one_pos.trans hr)]
  simp only [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  constructor <;> linarith [(abs_le.mp diff).1, (abs_le.mp diff).2]

theorem small_rescale (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (ε : ℝ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Poly D,
      (∀ z, star z ⬝ᵥ z = 1 → |(ev z P).re - Real.log (B z)| ≤ δ) →
      ∀ z, star z ⬝ᵥ z = 1 →
        |(ev z (C (((1 + δ)⁻¹ : ℝ) : ℂ) * P)).re - Real.log (B z)| ≤ ε := by
  obtain ⟨K, bound⟩ := unit_bound (F := fun z => Real.log (B z))
    (fun z v => b.continuousAt.log (p z v).ne')
  let δ := ε / (1 + |K|)
  have d : 0 < δ := div_pos e (by positivity)
  have de : δ * (1 + |K|) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ, d, ?_⟩
  intro P h z v
  have k : |Real.log (B z)| ≤ |K| :=
    (show |Real.log (B z)| ≤ K by simpa using bound z v).trans (le_abs_self _)
  have pos : 0 < 1 + δ := by positivity
  rw [map_mul, ev_C, Complex.re_ofReal_mul, inv_mul_eq_div, div_sub' pos.ne',
    abs_div, abs_of_pos pos, div_le_iff₀ pos]
  obtain ⟨l, u⟩ := abs_le.mp (h z v)
  obtain ⟨a, c⟩ := abs_le.mp k
  have low := mul_le_mul_of_nonneg_left a d.le
  have high := mul_le_mul_of_nonneg_left c d.le
  have nonneg := mul_nonneg e.le d.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SphereCalculus

#print axioms SphereCalculus.log_close
#print axioms SphereCalculus.small_rescale
