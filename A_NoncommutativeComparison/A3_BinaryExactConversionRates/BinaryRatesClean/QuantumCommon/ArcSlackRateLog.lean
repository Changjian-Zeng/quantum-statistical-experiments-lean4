import UseExchange
import Mathlib.Analysis.Calculus.LHopital

/-! First and second coefficients of the logarithm of a real
quadratic polynomial with constant term one. -/
namespace QuantumCommon
open Filter Topology
set_option maxHeartbeats 500000

theorem arcSlackRate_pos (x h : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < 1 + t*x + t^2*h := by
  have ha : Continuous (fun t : ℝ => 1 + t*x + t^2*h) := by fun_prop
  exact (ha.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (lt_mem_nhds (by simp))

theorem arcSlackRate_second (x h : ℝ) :
    Tendsto (fun t : ℝ => (Real.log (1 + t*x + t^2*h) - t*x) / t^2)
      (𝓝[>] 0) (𝓝 (h - x^2/2)) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hp := arcSlackRate_pos x h
  have hq (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ => 1 + s*x + s^2*h) (x + 2*t*h) t := by
    simpa using! (((hasDerivAt_id' t).mul_const x).const_add 1).add ((hq t).mul_const h)
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f := fun t => Real.log (1 + t*x + t^2*h) - t*x) (g := fun t => t^2)
    (f' := fun t => (x + 2*t*h)/(1 + t*x + t^2*h) - x) (g' := fun t => 2*t)
    ?_ (Eventually.of_forall hq) ?_ ?_ ?_ ?_
  · filter_upwards [hp] with t he
    simpa using! ((ha t).log he.ne').sub ((hasDerivAt_id' t).mul_const x)
  · filter_upwards [ht] with t he
    exact (mul_pos (by norm_num) he).ne'
  · have hc := (((ha 0).log (by simp)).sub ((hasDerivAt_id' (0:ℝ)).mul_const x)).continuousAt
    simpa [ContinuousWithinAt] using! hc.continuousWithinAt (s := Set.Ioi 0)
  · simpa [ContinuousWithinAt] using! (hq 0).continuousAt.continuousWithinAt (s := Set.Ioi 0)
  · let d := fun t : ℝ => (2*h - x^2 - t*x*h) / (2*(1 + t*x + t^2*h))
    have hc : ContinuousAt d 0 := by
      unfold d
      fun_prop (disch := norm_num)
    have hd : d 0 = h - x^2/2 := by unfold d; ring
    rw [← hd]
    refine (hc.continuousWithinAt (s := Set.Ioi 0)).congr' ?_
    filter_upwards [ht,hp] with t he hg
    dsimp only [d]
    rw [div_eq_div_iff (mul_pos (by norm_num) hg).ne' (mul_pos (by norm_num) he).ne']
    rw [sub_mul ((x + 2*t*h)/(1 + t*x + t^2*h)) x,
      mul_left_comm ((x + 2*t*h)/(1 + t*x + t^2*h)) 2,div_mul_cancel₀ _ hg.ne']
    ring

theorem arcSlackRate_first (x h : ℝ) :
    Tendsto (fun t : ℝ => Real.log (1 + t*x + t^2*h) / t)
      (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := (ht.mul (arcSlackRate_second x h)).add (tendsto_const_nhds (x := x))
  rw [zero_mul,zero_add] at hs
  apply hs.congr'
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin] with t he
  field_simp
  ring

end QuantumCommon
