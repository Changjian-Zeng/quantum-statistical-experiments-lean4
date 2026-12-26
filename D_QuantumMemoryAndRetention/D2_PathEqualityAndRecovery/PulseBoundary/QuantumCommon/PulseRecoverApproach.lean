import QuantumCommon.PulseRecoverStrip

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} {r : ℕ}

theorem pulse_recover_approach {T : ℂ → Fin r → Matrix κ ι ℂ} {Λ : Set ℂ}
    (hs : Complex.re ⁻¹' Set.Ioo 0 1 ⊆ Λ)
    (hc : ∀ i j k, ContinuousOn (fun z => T z i j k) (Complex.re ⁻¹' Set.Icc 0 1)) :
    ∃ b : ℕ → ℂ, (∀ᶠ n in atTop, b n ∈ Λ) ∧
      Tendsto (fun n => T (b n)) atTop (𝓝 (T 1)) := by
  let b : ℕ → ℂ := fun n => ((1 - (n:ℝ)⁻¹ : ℝ) : ℂ)
  have he : ∀ᶠ n in atTop, b n ∈ Complex.re ⁻¹' Set.Ioo 0 1 := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    have hp := inv_pos.mpr (zero_lt_one.trans hn')
    have hu := inv_lt_one_of_one_lt₀ hn'
    change 0 < 1 - (n:ℝ)⁻¹ ∧ 1 - (n:ℝ)⁻¹ < 1
    constructor <;> linarith
  have hb : Tendsto b atTop (𝓝[Complex.re ⁻¹' Set.Icc 0 1] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,he.mono (fun _ hn => Set.Ioo_subset_Icc_self hn)⟩
    have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [b,sub_zero,Complex.ofReal_one,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (ht.const_sub 1)
  refine ⟨b,he.mono (fun _ hn => hs hn),?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun n => fun j k => T (b n) i j k) atTop (𝓝 (fun j k => T 1 i j k))
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
    (hc i j k 1 (by simp)).tendsto.comp hb

end QuantumCommon
