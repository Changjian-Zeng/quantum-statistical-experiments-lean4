import QuantumCommon.WaveGrid
import QuantumCommon.WaveScale

/-! A count estimate above a threshold and its small-parameter extension. -/
noncomputable section
namespace QuantumCommon

def bandConstant (D s c M : ℝ) : ℝ :=
  min (bandRate D s * c^2) (1/(M * D^3))

variable {n d w H D s M c C : ℝ} {k : ℕ}

theorem band_constant_pos (hD : 1 ≤ D) (hs : 0 < s) (hc : 0 < c) (hM : 0 < M) :
    0 < bandConstant D s c M := by
  have hD' : 0 < D := by linarith
  exact lt_min (mul_pos (band_rate_pos hD hs) (by positivity)) (by positivity)

theorem band_scale_sharp (hn : 0 ≤ n) (hd : 0 ≤ d) (hc : 0 < C)
    (h : C * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k : ℝ)) :
    n ≤ max (((k : ℝ)/C)^2 * (1+d)) (((k : ℝ)/C) * (1+d)^3) := by
  have hd' : 0 < 1+d := by positivity
  rw [mul_comm C, ← le_div_iff₀ hc, min_le_iff] at h
  rcases h with h | h
  · have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (div_nonneg hn hd'.le), div_le_iff₀ hd'] at hs
    exact hs.trans (le_max_left _ _)
  exact ((div_le_iff₀ (pow_pos hd' 3)).mp h).trans (le_max_right _ _)

theorem band_capacity_grid (z : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hc : 0 < c) (hk : 1 ≤ k) :
    ∃ m : ℕ, ∃ t : Fin m → ℝ, bandGrid z H s w t ∧
      ((M < n/w^3 → (m : ℝ) * c^2 ≤ (k : ℝ)) →
        bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k : ℝ)) := by
  obtain ⟨m,t,ht,hm⟩ := band_grid z hn hd hw hD hs hwd hH
  refine ⟨m,t,ht,?_⟩
  intro h
  have hD' : 0 < D := by linarith
  have hpos : 0 ≤ min (Real.sqrt (n/(1+d))) (n/(1+d)^3) := by positivity
  unfold bandConstant
  rcases lt_or_ge M (n/w^3) with h' | h'
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hm (pow_pos hc 2).le).trans (h h')
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos).trans ?_
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ h1
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  exact (min_le_right _ _).trans ((band_ratio hn.le hd hw hD hwd).trans
    (mul_le_mul_of_nonneg_right h' (by positivity)))

theorem band_capacity (z : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hc : 0 < c) (hk : 1 ≤ k)
    (hgrid : M < n/w^3 → ∀ m (t : Fin m → ℝ), bandGrid z H s w t →
      (m : ℝ)*c^2 ≤ (k : ℝ)) :
    bandConstant D s c M * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k : ℝ) := by
  obtain ⟨m,t,ht,h⟩ := band_capacity_grid z hn hd hw hD hs hwd hH hM hc hk
  exact h (fun h' => hgrid h' m t ht)

theorem band_fixed (z : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hc : 0 < c) (hk : 1 ≤ k)
    (hgrid : M < n/w^3 → ∀ m (t : Fin m → ℝ), bandGrid z H s w t →
      (m : ℝ)*c^2 ≤ (k : ℝ)) :
    let C := bandConstant D s c M
    n ≤ max (((k : ℝ)/C)^2 * (1+d)) (((k : ℝ)/C) * (1+d)^3) ∧
    n ≤ max (((k : ℝ)/C)^2) ((k : ℝ)/C) * (1+d)^3 := by
  have h := band_capacity z hn hd hw hD hs hwd hH hM hc hk hgrid
  have hC := band_constant_pos hD hs hc hM
  exact ⟨band_scale_sharp hn.le hd hC h, band_scale hn.le hd hC h⟩

end QuantumCommon
