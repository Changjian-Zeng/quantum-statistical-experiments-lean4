import QuantumCommon.WaveDecay

/-! Scale-independent truncation for a family of spectral decay rates. -/
namespace QuantumCommon

variable {κ D α α₀ e u c B E L U : ℝ} {R : ℕ}

private theorem source_ratio_le {r : ℕ} (hk : 0 ≤ κ) (ha : α ≤ α₀)
    (ht : α₀ < 1/2) (hr : r ≤ R+1) :
    2*κ*D^2*waveRatio α^(R+1)/(1-waveRatio α)^2 ≤
      2*κ*D^2*waveRatio α₀^r/(1-waveRatio α₀)^2 := by
  have hn : 0 ≤ waveRatio α := (Real.exp_pos _).le
  obtain ⟨hp,hq⟩ := wave_ratio ht
  have hm : waveRatio α ≤ waveRatio α₀ := Real.exp_le_exp.mpr (sub_le_sub_right ha _)
  have hs := sub_pos.mpr hq
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hn hm (R+1)).trans (pow_le_pow_of_le_one hp hq.le hr))
    (by positivity)) (pow_pos hs _) (pow_le_pow_left₀ hs.le (sub_le_sub_left hm 1) _)

theorem source_cut_uniform (D : ℝ) (hk : 0 ≤ κ) (ht : α₀ < 1/2)
    (hc : 2*e+u < c) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ α ≤ α₀,
      2*e + 2*κ*D^2*waveRatio α^(R+1)/(1-waveRatio α)^2 + u ≤ c := by
  obtain ⟨hp,hq⟩ := wave_ratio ht
  obtain ⟨r,hr⟩ := wave_geometric_small (C := κ*D^2) hp hq (sub_pos.mpr hc)
  rw [← mul_assoc 2 κ] at hr
  refine ⟨r, fun R hR α ha => ?_⟩
  have hx := (source_ratio_le hk ha ht (Nat.le_succ_of_le hR)).trans hr
  linarith only [hx]

theorem source_scale (hB : 0 ≤ B) (hk : 0 ≤ κ) (hL : 0 ≤ L) (ha : α ≤ α₀)
    (ht : α₀ < 1/2) (hE : E ≤ e*L*Real.sqrt B) (hU : U ≤ u*L*B)
    (hc : 2*e + 2*κ*D^2*waveRatio α₀^(R+1)/(1-waveRatio α₀)^2 + u ≤ c) :
    2*E*Real.sqrt B +
      2*(κ*L*(D*Real.sqrt B)*(D*Real.sqrt B))*waveRatio α^(R+1)/(1-waveRatio α)^2 +
      U ≤ L*(c*B) := by
  have hx := source_ratio_le (D := D) hk ha ht (le_refl (R+1))
  have hy := (add_le_add (add_le_add (le_refl (2*e)) hx) (le_refl u)).trans hc
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2))
      (Real.sqrt_nonneg B)) (le_refl _)) hU) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hB) hL)
  exact le_of_eq (by ring_nf; rw [Real.sq_sqrt hB]; ring)

end QuantumCommon
