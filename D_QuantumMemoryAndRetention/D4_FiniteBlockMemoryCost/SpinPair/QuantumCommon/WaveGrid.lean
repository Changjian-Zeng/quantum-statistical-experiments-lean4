import QuantumCommon.WaveMesh

/-! Explicit counts for intervals of width controlled by two regimes. -/
noncomputable section
namespace QuantumCommon

def bandRate (D s : ℝ) : ℝ := 1 / (4*s*D^3)

variable {n d w H D s : ℝ}

theorem band_ratio (hn : 0 ≤ n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hwd : w ≤ D*(1+d)) :
    n/(1+d)^3 ≤ n/w^3 * D^3 := by
  have hD' : 0 < D := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwd 3) hn
  rw [mul_pow] at hh
  exact hh.trans_eq (by ring)

theorem band_rate_pos (hD : 1 ≤ D) (hs : 0 < s) : 0 < bandRate D s := by
  have hD' : 0 < D := by linarith
  unfold bandRate
  positivity

theorem band_grid (z : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w))) :
    ∃ m : ℕ, ∃ t : Fin m → ℝ, bandGrid z H s w t ∧
      bandRate D s * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (m : ℝ) := by
  have hD' : 0 < D := by linarith
  have hH' : 0 ≤ H := by rw [hH]; positivity
  obtain ⟨m,t,hg,hm⟩ := band_mesh z hH' hs hw
  refine ⟨m,t,hg,le_trans ?_ hm⟩
  rw [bandRate, one_div, inv_mul_le_iff₀ (by positivity), hH]
  rcases le_total (n/w^2) (Real.sqrt (n*w)) with h | h
  · rw [min_eq_left h]
    refine (min_le_right _ _).trans ((band_ratio hn.le hd hw hD hwd).trans_eq ?_)
    field_simp
  rw [min_eq_right h]
  refine (min_le_left _ _).trans ?_
  have hD6 : D ≤ (D^3)^2 := by
    have hh := le_mul_of_one_le_right hD'.le (one_le_pow₀ (n := 5) hD)
    exact hh.trans_eq (by ring)
  have hwd' := hwd.trans (mul_le_mul_of_nonneg_right hD6 (by positivity))
  calc
    _ ≤ Real.sqrt (n*w) / w * D^3 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (show n * w^2 ≤ n * w * ((D^3)^2 * (1+d)) from
        (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hwd' (by positivity))).trans_eq
          (by ring)
    _ = _ := by field_simp

end QuantumCommon
