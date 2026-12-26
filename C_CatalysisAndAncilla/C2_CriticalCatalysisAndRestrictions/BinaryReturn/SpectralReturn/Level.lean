import SpectralReturn.Grid

noncomputable section
namespace SpectralReturn
open LatticeReturn Real Filter Topology
set_option maxHeartbeats 1200000

theorem levels {u v J : ℝ} (hu : 0 < u) (hv : u < v) (hj : 0 < J) (k : ℕ)
    (hk : 2 ≤ k) (level : log (√(v/u)) = J*((k:ℝ)-1/2)) {V F : ℝ → ℝ}
    (hV : Tendsto V (𝓝 0) (𝓝 0)) (hF : Tendsto F (𝓝 0) (𝓝 0)) :
    ∀ᶠ M : ℕ in atTop, let q : ℝ := 1 / (M:ℝ)
      0 < q ∧ 0 < J+F q ∧
      (J+F q)*((k:ℝ)-1) < log (√((v+V q)/(u+V q))) ∧
      log (√((v+V q)/(u+V q))) < (J+F q)*(k:ℝ) := by
  have hq : Tendsto (fun M : ℕ => 1/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht (z : ℝ) : Tendsto (fun M : ℕ => z+V (1/(M:ℝ))) atTop (𝓝 z) := by
    simpa only [Function.comp_def,add_zero] using (hV.comp hq).const_add z
  have hf : Tendsto (fun M : ℕ => J+F (1/(M:ℝ))) atTop (𝓝 J) := by
    simpa only [Function.comp_def,add_zero] using (hF.comp hq).const_add J
  have hr := ((ht v).div (ht u) hu.ne').sqrt.log
    (sqrt_pos.mpr (div_pos (hu.trans hv) hu)).ne'
  have lo := (hf.mul_const ((k:ℝ)-1)).eventually_lt hr (by linarith)
  have hi := hr.eventually_lt (hf.mul_const (k:ℝ)) (by linarith)
  filter_upwards [eventually_ge_atTop k,hf.eventually (lt_mem_nhds hj),lo,hi]
    with M hM h₁ h₂ h₃
  have mp : 0 < M := (show 0 < 2 by norm_num).trans_le (hk.trans hM)
  exact ⟨by positivity,h₁,h₂,h₃⟩

theorem scaled_grid (C D : Step) (M : ℕ) (hM : 0 < M) :
    (1/(M:ℝ))^2 * (grid C D M 1 (Or.inr rfl)).variance 0 =
      C.variance 0 + (1/(M:ℝ))^2*D.variance 0 := by
  rw [grid_var, Nat.cast_one, one_pow, one_mul]
  field_simp

end SpectralReturn
