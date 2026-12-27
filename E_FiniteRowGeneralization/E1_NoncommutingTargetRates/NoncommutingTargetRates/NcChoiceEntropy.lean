import NcChoiceGamma

namespace NoncommutingTargetRates
open Real Finset

variable {T D : Type} [Fintype T] [Preorder T] [Fintype D] [Nonempty D] {a ε : ℝ} {h : ℕ}

scoped notation "ChoiceGrowth" => (fun (d : ℕ) (M δ ρ : ℝ) =>
    4 * (Real.binEntropy δ + δ * Real.log d) + 2 * Real.binEntropy ρ +
      2 * ρ * Real.log (DimRate d M))

theorem choice_radius {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, 0 ≤ z → z < r → binEntropy z + z * x < t := by
  have hc : ContinuousAt (fun z => binEntropy z + z * x) (0:ℝ) := by fun_prop
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc t ht
  refine ⟨r,hr,fun z hz hz' => ?_⟩
  have hu := h (x := z) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hz])
  rw [Real.dist_eq] at hu
  exact lt_of_le_of_lt (le_abs_self _) (by simpa using hu)

theorem choice_entropy (d h : ℕ) (M : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧ s < ε ∧
      ∀ δ ρ : ℝ, 0 ≤ δ → δ ≤ ρ → ρ ≤ s → ChoiceGrowth d M δ ρ < ChoiceGap h a := by
  have hp : 0 < ChoiceGap h a / 6 := div_pos (choice_gap_pos h ha) (by norm_num)
  obtain ⟨r,hr,hδ⟩ := choice_radius hp (log d)
  obtain ⟨t,ht,hρ⟩ := choice_radius hp (log (DimRate d M))
  let s := min (min r t) (min ε (1/2))
  have hs : 0 < s := by unfold s; positivity
  have hu := half_lt_self hs
  have hv : s ≤ min ε (1/2) := min_le_right _ _
  have hw : s ≤ min r t := min_le_left _ _
  refine ⟨s/2,half_pos hs,hu.trans_le (hv.trans (min_le_right _ _)),
    hu.trans_le (hv.trans (min_le_left _ _)),?_⟩
  intro δ ρ hd hq hs'
  have hh := hs'.trans_lt hu
  have h1 := hδ δ hd ((hq.trans_lt hh).trans_le (hw.trans (min_le_left _ _)))
  have h2 := hρ ρ (hd.trans hq) (hh.trans_le (hw.trans (min_le_right _ _)))
  linarith only [h1,h2]

theorem choice_series {d m g l : ℕ} {M ρ δ : ℝ}
    (hd : 0 < d) (hm : 1 ≤ M)
    (hδ : 0 ≤ δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1/2)
    (hl : (l:ℝ) ≤ m*δ) (hg : (g:ℝ) ≤ m*ρ)
    (he : ChoiceGrowth d M δ ρ ≤ ChoiceGap h a) :
    (DimSeries m l d)^4 * (DimSeries m g (DimRate d M))^2 ≤ exp (m*ChoiceGap h a) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hw := dim_scale_one d hd hm
  have h1 := pow_le_pow_left₀ (dim_series_nonneg _ _ (Nat.cast_nonneg _))
    (dim_entropy hd' hδ (hr.trans hr') hl) 4
  have h2 := pow_le_pow_left₀ (dim_series_nonneg _ _ (zero_le_one.trans hw))
    (dim_entropy hw (hδ.trans hr) hr' hg) 2
  refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]

end NoncommutingTargetRates
