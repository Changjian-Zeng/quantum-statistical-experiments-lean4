import QuantumCommon.BandPair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I S : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype S]
    {W Z : Matrix F F ℂ} {X Y : F → ℝ} {u v : I → F → ℂ} {π : I → S}
    {t w G H A E α κ δ p ε a D : ℝ} {n m N R : ℕ}

theorem band_evidence (hW : Wᴴ * W = 1) (hZ : Zᴴ * Z = 1)
    (hu : bandBounds W X u π t N H A E G) (hv : bandBounds Z Y v π w N H A E G)
    (hR : R ≤ N) (hα : α < 1/2) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (hc : ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j →
      bandAngle (wavePieces (fun _ => W) (fun _ => X) t (t+N) u l)
        (wavePieces (fun _ => Z) (fun _ => Y) w (w+N) v j) π G
        (κ * Real.exp (α*((l:ℝ)+j))))
    (hl : ∀ i, let x := waveBelow W X (t-a) *ᵥ u i
               let y := waveBelow Z Y (w+R) *ᵥ v i
               waveReal x y ≤ δ * (waveNorm x * waveNorm y))
    (hdc : 2*E*H + 2*(κ*A*A)*waveRatio α^(R+1)/(1-waveRatio α)^2 + δ*H*H ≤ D) :
    waveEvidence (fun _ => W) (fun _ => Z) (fun _ => X) (fun _ => Y) u v t w a R D :=
  ⟨t+N,w+N,α,A,A,κ,H,E,δ*H*H,N,le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_right (by positivity),le_rfl,le_rfl,
    add_le_add le_rfl (Nat.cast_le.mpr hR),add_le_add le_rfl (Nat.cast_le.mpr hR),
    hE,hH,hu.1,hv.1,hu.2.1,hv.2.1,hα,hA,hA,hk,
    fun l h j h' ho => band_two hu hv l j h h' (hc l h j h' ho),
    band_control hW hZ hu.1 hv.1 hH hd hl,hdc⟩

end QuantumCommon
