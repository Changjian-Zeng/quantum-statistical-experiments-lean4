import QuantumCommon.WaveSpectral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]

variable [DecidableEq F]

def waveEvidence
    (W Z : I → Matrix F F ℂ) (X Y : I → F → ℝ) (u v : I → F → ℂ)
    (t p a : ℝ) (R : ℕ) (D : ℝ) : Prop :=
  ∃ (z w α A B L H E U : ℝ) (N : ℕ),
    t ≤ z ∧ p ≤ w ∧ z ≤ t+(N:ℝ) ∧ w ≤ p+(N:ℝ) ∧
    t+(R:ℝ) ≤ z ∧ p+(R:ℝ) ≤ w ∧ 0 ≤ E ∧ 0 ≤ H ∧
    (∑ i, waveNorm (u i)^2 ≤ H^2) ∧ (∑ i, waveNorm (v i)^2 ≤ H^2) ∧
    (∑ i, waveNorm (u i - waveBelow (W i) (X i) z *ᵥ u i)^2 ≤ E^2) ∧
    (∑ i, waveNorm (v i - waveBelow (Z i) (Y i) w *ᵥ v i)^2 ≤ E^2) ∧
    α < 1/2 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ L ∧
    (∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j →
      waveTwo (wavePieces W X t z u l) (wavePieces Z Y p w v j)
        (A * Real.exp (-(l:ℝ)/2)) (B * Real.exp (-(j:ℝ)/2))
        (L * Real.exp (α*((l:ℝ)+j)))) ∧
    waveControl (fun i => waveBelow (W i) (X i) (t-a) *ᵥ u i)
      (fun i => waveBelow (Z i) (Y i) (p+R) *ᵥ v i) U ∧
    2*E*H + 2*(L*A*B)*waveRatio α^(R+1)/(1-waveRatio α)^2 + U ≤ D

theorem wave_evidence
    (W Z : I → Matrix F F ℂ) (X Y : I → F → ℝ) (u v : I → F → ℂ)
    (t p a : ℝ) (R : ℕ) (D : ℝ)
    (hW : ∀ i, (W i)ᴴ * W i = 1) (ha : 0 ≤ a)
    (h : waveEvidence W Z X Y u v t p a R D) :
    waveCut u v (fun i => waveBand (W i) (X i) (t-a) (t+R) *ᵥ u i)
      (fun i => waveBelow (Z i) (Y i) (p+R) *ᵥ v i) D := by
  obtain ⟨z,w,α,A,B,L,H,E,U,N,ht,hp,htn,hpn,htr,hpr,he,hh,hu,hv,hf,hg,
    hal,hA,hB,hL,hc,hl,hd⟩ := h
  exact wave_spectral W Z X Y u v hW ht hp ha htn hpn htr hpr he hh hu hv hf hg
    hal hA hB hL hc hl hd

end QuantumCommon
