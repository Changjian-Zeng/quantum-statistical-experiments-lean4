import QuantumCommon.BandDecay

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I S : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype S]
    {W Z : Matrix F F ℂ} {X Y : F → ℝ} {u v : I → F → ℂ} {π : I → S}
    {t w G H A E α κ δ p ε a D : ℝ} {n m N R : ℕ}

def bandAngle (u v : I → F → ℂ) (π : I → S) (G k : ℝ) : Prop :=
  ∃ g : S → ℝ, (∀ s, g s ∈ Set.Icc (0:ℝ) 1) ∧ ∑ s, g s ≤ G ∧
    ∀ i, waveReal (u i) (v i) ≤ k * g (π i) * (waveNorm (u i) * waveNorm (v i))

theorem band_two (hu : bandBounds W X u π t N H A E G)
    (hv : bandBounds Z Y v π w N H A E G)
    (l j : ℕ) (hl : l < N+1) (hj : j < N+1)
    (h : bandAngle (wavePieces (fun _ => W) (fun _ => X) t (t+N) u l)
      (wavePieces (fun _ => Z) (fun _ => Y) w (w+N) v j) π G κ) :
    waveTwo (wavePieces (fun _ => W) (fun _ => X) t (t+N) u l)
      (wavePieces (fun _ => Z) (fun _ => Y) w (w+N) v j)
      (A * Real.exp (-(l:ℝ)/2)) (A * Real.exp (-(j:ℝ)/2)) κ := by
  obtain ⟨g,hg,hG,ha⟩ := h
  exact ⟨fun i => g (π i),fun i => (hg (π i)).1,
    hu.2.2 l hl g hg hG,hv.2.2 j hj g hg hG,ha⟩

theorem band_control (hW : Wᴴ * W = 1) (hZ : Zᴴ * Z = 1)
    (hu : ∑ i, waveNorm (u i)^2 ≤ H^2) (hv : ∑ i, waveNorm (v i)^2 ≤ H^2)
    (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (h : ∀ i, let x := waveBelow W X t *ᵥ u i
              let y := waveBelow Z Y w *ᵥ v i
              waveReal x y ≤ δ * (waveNorm x * waveNorm y)) :
    waveControl (fun i => waveBelow W X t *ᵥ u i)
      (fun i => waveBelow Z Y w *ᵥ v i) (δ*H*H) := by
  obtain ⟨hp,hi⟩ := wave_below W X hW t
  obtain ⟨hp',hi'⟩ := wave_below Z Y hZ w
  exact ⟨fun _ => 1,H,H,δ,fun _ => zero_le_one,hd,hH,hH,
    (band_project_sum _ u _ (fun _ => ⟨zero_le_one,le_rfl⟩) hp hi).trans hu,
    (band_project_sum _ v _ (fun _ => ⟨zero_le_one,le_rfl⟩) hp' hi').trans hv,
    fun i => by rw [mul_one]; exact h i,le_rfl⟩

end QuantumCommon
