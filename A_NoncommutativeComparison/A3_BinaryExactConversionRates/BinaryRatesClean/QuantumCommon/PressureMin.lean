import QuantumCommon.Weight
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A stationary exponential tilt for any pair of positive probability
vectors. Equal endpoint values give an interior stationary point even
when the pressure is constant. -/
namespace QuantumCommon
variable {I : Type} [Fintype I] {p d : I → ℝ}

theorem pressure_deriv (p d : I → ℝ) (s : ℝ) :
    HasDerivAt (pressure p d)
      (∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i)) s := by
  unfold pressure
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul, mul_assoc] using
    (((hasDerivAt_id' s).mul_const (Real.log (d i))).exp.const_mul (p i))

theorem pressure_support (hp : ∀ i, 0 < p i) (d : I → ℝ) (s t : ℝ) :
    pressure p d s + (t-s)*(∑ i, p i * Real.exp (s*Real.log (d i))*Real.log (d i)) ≤
      pressure p d t := by
  unfold pressure
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-s)*Real.log (d i)))
    (mul_nonneg (hp i).le (Real.exp_pos (s*Real.log (d i))).le)
  rw [mul_assoc (p i) _ (Real.exp _), ← Real.exp_add, show s*Real.log (d i) + (t-s)*Real.log (d i) =
    t*Real.log (d i) by ring] at h
  linarith only [h]

theorem pressure_min_interior (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (h₀ : ∑ i, p i = 1) (h₁ : ∑ i, p i * d i = 1) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, (∀ t, pressure p d s ≤ pressure p d t) ∧
      (∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i)) = 0 := by
  have hc : ContinuousOn (pressure p d) (Set.Icc 0 1) :=
    fun s _ => (pressure_deriv p d s).continuousAt.continuousWithinAt
  have he : pressure p d 0 = pressure p d 1 := by
    simp only [pressure, zero_mul, Real.exp_zero, mul_one, one_mul,
      Real.exp_log (hd _), h₀, h₁]
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => ∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i))
    zero_lt_one hc he (fun t _ => pressure_deriv p d t)
  refine ⟨s, hs, fun t => ?_, h⟩
  simpa only [h, mul_zero, add_zero] using pressure_support hp d s t

theorem pressure_min (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (h₀ : ∑ i, p i = 1) (h₁ : ∑ i, p i * d i = 1) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, IsMinOn (pressure p d) (Set.Icc 0 1) s ∧
      (∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i)) = 0 := by
  obtain ⟨s, hs, hmin, h⟩ := pressure_min_interior hp hd h₀ h₁
  exact ⟨s, ⟨hs.1.le, hs.2.le⟩, fun t _ => hmin t, h⟩

end QuantumCommon

