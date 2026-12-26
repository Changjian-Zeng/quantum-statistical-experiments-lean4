import QuantumCommon.PulseRecoverStrip
import QuantumCommon.PulseRecoverScalar

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_recover_bdd {F : ℂ → Fin r → Matrix κ ι ℂ} (V : Fin r → Matrix κ ι ℂ)
    (hb : ∃ M : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Icc 0 1, (pulseInner (F z) (F z)).re ≤ M) :
    BddAbove ((norm ∘ fun z => pulseInner V (F z)) '' (Complex.re ⁻¹' Set.Icc 0 1)) := by
  obtain ⟨M,hm⟩ := hb
  refine ⟨Real.sqrt ((max 1 M) * (pulseInner V V).re), ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact pulse_recover_test_norm V (F z) (lt_max_of_lt_left zero_lt_one)
    ((hm z hz).trans (le_max_right 1 M))

end QuantumCommon
