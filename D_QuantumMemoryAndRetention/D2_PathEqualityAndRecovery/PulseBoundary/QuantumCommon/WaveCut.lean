import QuantumCommon.WaveExpansion
import QuantumCommon.WaveGeometric

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]

def waveCut (u v a b : I → F → ℂ) (D : ℝ) : Prop :=
  ∃ (x y : ℕ → I → F → ℂ) (e : I → F → ℂ) (N R : ℕ) (E H C r A : ℝ),
    R ≤ N ∧ 0 ≤ E ∧ 0 ≤ H ∧ 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
    (∑ i, waveNorm (u i - waveSum x N i)^2 ≤ E^2) ∧
    (∑ i, waveNorm (v i - waveSum y N i)^2 ≤ E^2) ∧
    (∑ i, waveNorm (waveSum x N i)^2 ≤ H^2) ∧ (∑ i, waveNorm (v i)^2 ≤ H^2) ∧
    (∀ l < N, ∀ j < N, R ≤ l ∨ R ≤ j → waveControl (x l) (y j) (C * r^l * r^j)) ∧
    waveControl e (waveSum y R) A ∧
    a = (fun i => waveSum x R i - e i) ∧ b = waveSum y R ∧
    2*E*H + 2*C*r^R/(1-r)^2 + A ≤ D

theorem wave_cut {u v a b : I → F → ℂ} {D : ℝ} (h : waveCut u v a b D) :
    ∑ i, (waveReal (u i) (v i) - waveReal (a i) (b i)) ≤ D := by
  obtain ⟨x,y,e,N,R,E,H,C,r,A,hR,hE,hH,hC,hr,hr',hu,hv,hx,hy,hg,he,rfl,rfl,hD⟩ := h
  have hf := wave_far u v (waveSum x N) (waveSum y N) hE hH hu hv hx hy
  have hh := wave_geometric (fun l j => waveCorr (x l) (y j)) hR hC hr hr'
    (fun l hl j hj ht => wave_control (hg l hl j hj ht))
  rw [← wave_expand, ← wave_expand] at hh
  rw [Finset.sum_sub_distrib] at hf ⊢
  change waveCorr u v - waveCorr (waveSum x N) (waveSum y N) ≤ _ at hf
  change waveCorr u v - waveCorr _ _ ≤ _
  rw [wave_subtract]
  linarith only [hf, hh, wave_control he, hD]

end QuantumCommon
