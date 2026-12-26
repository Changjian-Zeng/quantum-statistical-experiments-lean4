import QuantumCommon.WaveCut
import QuantumCommon.WaveWeights
import QuantumCommon.WaveCutSlice

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]

variable [DecidableEq F]

set_option maxHeartbeats 800000 in
theorem wave_spectral
    (W Z : I → Matrix F F ℂ) (X Y : I → F → ℝ) (u v : I → F → ℂ)
    {t p z w a α A B L H E D U : ℝ} {N R : ℕ}
    (hW : ∀ i, (W i)ᴴ * W i = 1)
    (ht : t ≤ z) (hp : p ≤ w) (ha : 0 ≤ a)
    (htn : z ≤ t+(N:ℝ)) (hpn : w ≤ p+(N:ℝ))
    (htr : t+(R:ℝ) ≤ z) (hpr : p+(R:ℝ) ≤ w)
    (he : 0 ≤ E) (hh : 0 ≤ H) (hu : ∑ i, waveNorm (u i)^2 ≤ H^2)
    (hv : ∑ i, waveNorm (v i)^2 ≤ H^2)
    (hfar : ∑ i, waveNorm (u i - waveBelow (W i) (X i) z *ᵥ u i)^2 ≤ E^2)
    (hfar' : ∑ i, waveNorm (v i - waveBelow (Z i) (Y i) w *ᵥ v i)^2 ≤ E^2)
    (hα : α < 1/2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j →
      waveTwo (wavePieces W X t z u l) (wavePieces Z Y p w v j)
        (A * Real.exp (-(l:ℝ)/2)) (B * Real.exp (-(j:ℝ)/2))
        (L * Real.exp (α*((l:ℝ)+j))))
    (hlow : waveControl (fun i => waveBelow (W i) (X i) (t-a) *ᵥ u i)
      (fun i => waveBelow (Z i) (Y i) (p+R) *ᵥ v i) U)
    (hD : 2*E*H + 2*(L*A*B)*waveRatio α^(R+1)/(1-waveRatio α)^2 + U ≤ D) :
    waveCut u v (fun i => waveBand (W i) (X i) (t-a) (t+R) *ᵥ u i)
      (fun i => waveBelow (Z i) (Y i) (p+R) *ᵥ v i) D := by
  have hrn : R ≤ N := by exact_mod_cast (le_of_add_le_add_left (htr.trans htn))
  have hc : ∑ i, waveNorm (waveBelow (W i) (X i) z *ᵥ u i)^2 ≤ H^2 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hu
    obtain ⟨hd,hi⟩ := wave_below (W i) (X i) (hW i) z
    exact pow_le_pow_left₀ (waveNorm_nonneg _) (wave_contract _ hd hi _) 2
  refine ⟨wavePieces W X t z u,wavePieces Z Y p w v,
    fun i => waveBelow (W i) (X i) (t-a) *ᵥ u i,N+1,R+1,E,H,L*A*B,waveRatio α,U,
    Nat.succ_le_succ hrn,he,hh,by positivity,(wave_ratio hα).1,(wave_ratio hα).2,
    ?_,?_,?_,hv,fun l hl j hj h => wave_two hA hB hL l j (hg l hl j hj h),
    ?_,wave_pieces_strip W X t z u ht htr ha,wave_pieces_keep Z Y p w v hp hpr,hD⟩
  · rw [← wave_pieces_last W X t z u ht htn]
    exact hfar
  · rw [← wave_pieces_last Z Y p w v hp hpn]
    exact hfar'
  · rw [← wave_pieces_last W X t z u ht htn]
    exact hc
  · rw [← wave_pieces_keep Z Y p w v hp hpr]
    exact hlow

end QuantumCommon
