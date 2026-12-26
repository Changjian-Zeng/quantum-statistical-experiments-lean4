import QuantumCommon.StripTargetValue
import QuantumCommon.BandTransfer

noncomputable section
namespace QuantumCommon
open Real

theorem strip_target_axis {x y : ℝ} {h i k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hi : i ≤ h) (hk : k ≤ h) (h0 : i = 0 ∨ k = 0) :
    targetEstimate x y h i k = |spinEntry x y h i k| := by
  rcases h0 with rfl|rfl
  · simp [targetEstimate,target_axis hx hy]
  · rw [spin_entry_symm x y hi hk,target_axis hx hy]
    by_cases h' : i = 0 <;> simp [targetEstimate,h']

theorem strip_target_axis_value {p q x y t v r a b ℓ e μ w γ g : ℝ} {m : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g)
    (ht : bandTilt m p q x y r a b ℓ e μ w γ)
    (hm : bandMargin m p q x y t v g)
    (j : Fin (m/2+1)) (hj : ⌊targetReach p m j t⌋₊ = 0 ∨ ⌊targetReach q m j v⌋₊ = 0) :
    bandTipValue m p q x y t v g j ≤ (1+1/(2*g))*bandGain m p q r a b e μ t v γ w j := by
  have hb := band_gain ht j t v
  obtain ⟨_,hp,hp',_,_,_,_,_,ha,_,he,_,_,hμ,_,_,hg'⟩ := ht
  have hℓ := (mul_pos ha (spin_slope_pos hp hp')).trans_eq he
  dsimp only [bandTipValue]
  split
  · next h =>
    obtain ⟨hi,hk,_⟩ := hm j h.1 h.2
    have hi' : ⌊targetReach p m j t⌋₊ ≤ m-2*j.val := by exact_mod_cast (Nat.floor_le h.1).trans hi
    have hk' : ⌊targetReach q m j v⌋₊ ≤ m-2*j.val := by exact_mod_cast (Nat.floor_le h.2).trans hk
    rw [strip_target_axis hx hy hi' hk' hj]
    refine mul_le_mul_of_nonneg_left ((band_filter_entry _ hμ.le hℓ.le h.1 h.2 hg').trans ?_)
      (by positivity)
    exact le_trans (le_of_eq (by congr 1; ring)) hb
  · exact mul_nonneg (by positivity) ((exp_pos _).le.trans hb)

end QuantumCommon
