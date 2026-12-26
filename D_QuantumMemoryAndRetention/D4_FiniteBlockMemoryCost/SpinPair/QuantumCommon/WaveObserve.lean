import QuantumCommon.WavePull
import QuantumCommon.WaveOutputs
import QuantumCommon.WaveTestError

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

variable {Y S : Type} [Fintype Y] [Fintype S]

theorem wave_observe
    (K : J → Matrix F G ℂ) (V : S → Matrix Y F ℂ) (g : S → ℝ)
    (hv : ∑ s, (V s)ᴴ * V s = 1) (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (x : I → G → ℂ) (P : S → Matrix Y Y ℂ) (X : Matrix G G ℂ) (Z : Matrix F F ℂ)
    {ε a : ℝ}
    (hp : ∀ s, (P s).IsHermitian) (hi : ∀ s, P s * P s = P s)
    (ha : 0 ≤ a) (hx : waveFrame x ≤ (a:ℂ) • X)
    (he : waveError (waveChannel K X) Z ε) :
    ∑ r : I × J × S, g r.2.2 * waveNorm (P r.2.2 *ᵥ (V r.2.2 *ᵥ (K r.2.1 *ᵥ x r.1)))^2 ≤
      a * ((∑ s, g s * (P s * (V s * Z * (V s)ᴴ)).trace.re) + ε) := by
  rw [wave_outputs K x V P g hp hi, ← wave_pull_trace, ← wave_pull_trace]
  obtain ⟨hm,hn⟩ := wave_pull V P g hv hp hi hg
  have hh := wave_channel_mono K hx
  rw [wave_channel_smul] at hh
  exact wave_test_error he ha hh _ hm hn

end QuantumCommon
