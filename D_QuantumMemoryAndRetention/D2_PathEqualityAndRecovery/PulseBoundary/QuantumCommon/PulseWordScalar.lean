import QuantumCommon.PulseWordRay
import QuantumCommon.PulseWordDirection

noncomputable section
namespace QuantumCommon
open Filter Topology

theorem pulse_scalar {φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.re → (φ z).re ≤ 1)
    (h₀ : φ 0 = 1) (hd : (deriv φ 0).re = 0) :
    φ =ᶠ[𝓝 (0 : ℂ)] fun _ => 1 := by
  let f : ℂ → ℂ := fun z => 1 - φ z
  have hfa : AnalyticAt ℂ f 0 := (analyticAt_const (v := (1:ℂ))).sub ha
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.re → 0 ≤ (f z).re := by
    filter_upwards [h] with z hz hp
    simpa only [f, Complex.sub_re, Complex.one_re, sub_nonneg] using hz hp
  by_contra hn
  have hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro hz
    exact hn (hz.mono fun _ he => (sub_eq_zero.mp he).symm)
  obtain ⟨m,g,hg,hg₀,he⟩ := hfa.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z^m * g z := by
    simpa only [sub_zero, smul_eq_mul] using he
  have hm : 1 ≤ m := by
    by_contra! hl
    have hm : m = 0 := by omega
    have hz := hf.self_of_nhds
    simp [f,h₀,hm] at hz
    exact hg₀ hz.symm
  have h₁ : m = 1 → (g 0).re = 0 := by
    intro h₁
    have heq : f =ᶠ[𝓝 (0 : ℂ)] fun z => z*g z := by
      simpa only [EventuallyEq,h₁,pow_one] using hf
    have hder : HasDerivAt f (g 0) 0 := by
      have hdg := (hasDerivAt_id' (0:ℂ)).mul hg.differentiableAt.hasDerivAt
      simpa using hdg.congr_of_eventuallyEq heq
    have heq' := hder.unique (ha.differentiableAt.hasDerivAt.const_sub (1:ℂ))
    rw [heq',Complex.neg_re,hd,neg_zero]
  obtain ⟨z,hz,hneg⟩ := pulse_word_direction hg₀ hm h₁
  exact hneg.not_ge (pulse_word_ray hg.continuousAt hf hfr hz)

end QuantumCommon
