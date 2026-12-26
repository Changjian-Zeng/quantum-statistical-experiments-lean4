import QuantumCommon.BandTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m r d b N R : ℕ} {p q c s t w G H A E α κ δ a D ε J : ℝ}
    {I : Type} [Fintype I]

omit [Fintype I] in
theorem band_central (L : SpinPieces n m r) (x y : I → spinSpace n → ℂ)
    (hu : c^2+s^2=1) (hJ : 0 ≤ J) (hc : bandCentral m p q c s t w a J R)
    (i : I × SpinIndex n m r) :
    let X := waveBand 1 (targetEnergy p m) (t-a) (t+R) *ᵥ bandOut L x i
    let Y := waveBelow (spinTurn c s m) (targetEnergy q m) (w+R) *ᵥ bandOut L y i
    waveReal X Y ≤ J * (waveNorm X * waveNorm Y) :=
  target_band_below_angle hu (bandLabel i) _ _ (band_out_fixed L x i) (band_out_fixed L y i)
    (t-a) (t+R) (w+R) (hc (bandLabel i)) hJ

theorem band_use (L : SpinPieces n m r) (x y : I → spinSpace n → ℂ)
    (hu : c^2+s^2=1)
    (hx : bandBounds 1 (targetEnergy p m) (bandOut L x) bandLabel t N H A E G)
    (hy : bandBounds (spinTurn c s m) (targetEnergy q m) (bandOut L y)
      bandLabel w N H A E G)
    (hR : R ≤ N) (hα : α < 1/2) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (hl : bandLow m p q c s t w a δ R) (hh : bandHigh m p q c s t w G κ α R N)
    (hdc : 2*E*H + 2*(κ*A*A)*waveRatio α^(R+1)/(1-waveRatio α)^2 + δ*H*H ≤ D) :
    waveEvidence (fun _ => 1) (fun _ => spinTurn c s m)
      (fun _ => targetEnergy p m) (fun _ => targetEnergy q m)
      (bandOut L x) (bandOut L y) t w a R D := by
  refine band_evidence (by simp) (spin_turn_unit m hu) hx hy hR hα hH hA hE hk hd ?_ ?_ hdc
  · intro l h j h' hbig
    obtain ⟨g,hg,hG,hM⟩ := hh l h j h' hbig
    refine ⟨g,hg,hG,fun i => ?_⟩
    exact target_slice_angle hu (bandLabel i) _ _ (band_out_fixed L x i) (band_out_fixed L y i)
      t (t+N) w (w+N) l j (hM (bandLabel i))
      (mul_nonneg (mul_nonneg hk (Real.exp_pos _).le) (hg _).1)
  · intro i
    exact target_below_angle hu (bandLabel i) _ _ (band_out_fixed L x i) (band_out_fixed L y i)
      (t-a) (w+R) (hl (bandLabel i)) hd

end QuantumCommon
