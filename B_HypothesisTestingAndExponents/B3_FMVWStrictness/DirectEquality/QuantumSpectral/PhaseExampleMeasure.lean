import QuantumSpectral.PhaseExample
import QuantumSpectral.CompactDominance

/-! A common measure exists, but finite supports have a sharp length limit. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter
open scoped MatrixOrder ComplexOrder

theorem phase_measured : Measured phaseFamily (phaseState 0) := by
  have ha : ∀ z, (phaseFamily z).PosSemidef := fun z => phase_positive z
  have sparse : CompactSparse phaseFamily (phaseState 0) := by
    intro ε he
    refine Eventually.frequently (Eventually.of_forall fun n => ?_)
    obtain ⟨p,w,hw,hp⟩ := phase_blocks n
    refine ⟨_,p,w,hw,(hp n le_rfl).trans ?_⟩
    have nn := sum_psd (fun i => w i • matTensorPow (phaseFamily (p i)) n)
      (fun i => (tensor_positive (ha (p i)) n).smul (hw.1 i))
    exact le_smul_of_one_le_left nn.nonneg (Real.one_le_exp (by positivity))
  obtain ⟨a,_,_,b,c⟩ := compact_dominance phase_continuous ha (phase_positive 0)
  exact a.mp (c.mp (b.mp sparse))

theorem phase_truncation (N : ℕ) :
    IsLeast {k : ℕ | ∃ p : Fin k → Circle, ∃ w : Fin k → ℝ, Prior w ∧
      ∀ n : ℕ, n ≤ N → MixedDom (phaseFamily ∘ p) (phaseState 0) n w} (N+1) := by
  refine ⟨phase_blocks N, ?_⟩
  rintro k ⟨p,w,hw,all⟩
  exact phase_minimum p w hw.1 (all N le_rfl)

theorem phase_no_fixed {k : ℕ} (p : Fin k → Circle) :
    ¬ FixedDom (phaseFamily ∘ p) (phaseState 0) := by
  rintro ⟨w,hw,all⟩
  exact phase_failure p w hw.1 (all k)

end QuantumSpectral
