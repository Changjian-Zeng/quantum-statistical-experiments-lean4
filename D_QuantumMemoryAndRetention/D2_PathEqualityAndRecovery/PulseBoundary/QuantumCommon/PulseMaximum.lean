import Mathlib.Analysis.Complex.Hadamard
import QuantumCommon.PulseSaturation
import QuantumCommon.PulseRecoverBounded

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Filter Topology Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {r : ℕ} {T : ℂ → Fin r → Matrix κ ι ℂ}

theorem pulse_maximum
    (ha : ∀ z ∈ verticalStrip 0 1, ∀ i j k, AnalyticAt ℂ (fun w => T w i j k) z)
    (hc : ∀ i j k, ContinuousOn (fun z => T z i j k) (verticalClosedStrip 0 1))
    (hb : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, (pulseInner (T z) (T z)).re ≤ M)
    (h₀ : ∀ z : ℂ, z.re = 0 → (pulseInner (T z) (T z)).re ≤ 1)
    (h₁ : ∀ z : ℂ, z.re = 1 → (pulseInner (T z) (T z)).re ≤ 1) :
    ∀ z ∈ verticalClosedStrip 0 1, (pulseInner (T z) (T z)).re ≤ 1 := by
  intro z hz
  apply (pulse_recover_scalar _).mpr
  intro V
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (fun z => pulseInner V (T z)) hz
    (pulse_recover_strip V ha hc) (pulse_recover_bdd V hb)
    (fun w hw => (pulse_recover_scalar _).mp (h₀ w hw) V)
    (fun w hw => (pulse_recover_scalar _).mp (h₁ w hw) V)
  change ‖pulseInner V (T z)‖ ≤ _ at h
  rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by simp), sub_add_cancel, Real.rpow_one] at h
  exact h

theorem pulse_small_of_max
    (h : ∀ z ∈ verticalClosedStrip 0 1, (pulseInner (T z) (T z)).re ≤ 1) :
    pulseSmall T := by
  have hh : ∀ᶠ z : ℂ in 𝓝 0, z.re < 1 :=
    (Complex.continuous_re.tendsto 0).eventually (gt_mem_nhds (by simp))
  exact hh.mono fun z hz hz' => h z ⟨hz'.le,hz.le⟩

end QuantumCommon
