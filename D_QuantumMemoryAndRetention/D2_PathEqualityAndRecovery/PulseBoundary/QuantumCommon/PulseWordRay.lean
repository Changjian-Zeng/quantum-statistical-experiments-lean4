import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace QuantumCommon
open Filter Topology

theorem pulse_word_ray {m : ℕ} {g f : ℂ → ℂ} (hg : ContinuousAt g 0)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^m * g z)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.re → 0 ≤ (f z).re)
    {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (z^m * g 0).re := by
  let a (t : ℝ) := (t:ℂ) * (z+t)
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have ht : ContinuousAt a 0 := by unfold a; fun_prop
    simpa [a] using ht.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  have he : Tendsto (fun t : ℝ => ((z+t)^m * g (a t)).re)
      (𝓝[>] 0) (𝓝 ((z^m * g 0).re)) := by
    have ht : Tendsto (fun t : ℝ => z + t) (𝓝[>] 0) (𝓝 z) := by
      have ht : ContinuousAt (fun t : ℝ => z + t) 0 := by fun_prop
      simpa using ht.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
    exact (Complex.continuous_re.tendsto _).comp ((ht.pow m).mul (hg.tendsto.comp ha))
  apply ge_of_tendsto he
  filter_upwards [ha.eventually hf, ha.eventually h, self_mem_nhdsWithin] with t ht he ht'
  have hp : 0 < t := ht'
  have hl : 0 < (a t).re := by
    simp only [a,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]
    exact mul_pos hp (add_pos_of_nonneg_of_pos hz hp)
  have hr := he hl
  rw [ht, show a t = (t:ℂ) * (z+t) from rfl, mul_pow, mul_assoc,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hr
  exact nonneg_of_mul_nonneg_right hr (pow_pos hp m)

end QuantumCommon
