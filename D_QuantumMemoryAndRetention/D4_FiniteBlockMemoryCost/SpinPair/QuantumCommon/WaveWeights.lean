import QuantumCommon.WaveExpansion
import QuantumCommon.WaveDecay

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]

def waveTwo (u v : I → F → ℂ) (A B L : ℝ) : Prop :=
  ∃ g : I → ℝ, (∀ i, 0 ≤ g i) ∧
    (∑ i, g i * waveNorm (u i)^2 ≤ A^2) ∧ (∑ i, g i * waveNorm (v i)^2 ≤ B^2) ∧
    (∀ i, waveReal (u i) (v i) ≤ L * g i * (waveNorm (u i) * waveNorm (v i)))

theorem wave_two {u v : I → F → ℂ} {A B L α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (l j : ℕ)
    (h : waveTwo u v (A * Real.exp (-(l:ℝ)/2)) (B * Real.exp (-(j:ℝ)/2))
      (L * Real.exp (α*((l:ℝ)+j)))) :
    waveControl u v ((L*A*B) * waveRatio α ^ l * waveRatio α ^ j) := by
  obtain ⟨g,hg,hx,hy,ht⟩ := h
  exact ⟨g,_,_,_,hg,mul_nonneg hL (Real.exp_pos _).le,
    mul_nonneg hA (Real.exp_pos _).le,mul_nonneg hB (Real.exp_pos _).le,
    hx,hy,ht,(wave_decay α A B L l j).le⟩

end QuantumCommon
