import QuantumCommon.WinBase

/-! Uniform comparison of divided differences near a compact interval. -/
noncomputable section
namespace QuantumCommon
open Set Metric Filter Topology

def winSlope (x s : ℝ) : ℝ :=
  if s = 0 then Real.log x else s⁻¹ * (x^s - 1)

theorem winSlope_cont {x : ℝ} (hx : 0 < x) : Continuous (winSlope x) := by
  let f : ℝ → ℝ := fun s => x^s
  have hd : HasDerivAt f (Real.log x) 0 := by
    simpa [f] using (hasDerivAt_id' (0:ℝ)).const_rpow hx
  have he : winSlope x = dslope f 0 := by
    funext s
    by_cases hs : s = 0
    · subst s
      rw [winSlope, ite_eq_left rfl, dslope_same, hd.deriv]
    · rw [winSlope, ite_eq_right hs, dslope_of_ne _ hs, slope_def_field]
      simp [f, div_eq_mul_inv, mul_comm]
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    rw [he, continuousAt_dslope_same]
    exact hd.differentiableAt
  · have hc : ContinuousAt (fun r : ℝ => r⁻¹ * (x^r - 1)) s :=
      (continuousAt_id.inv₀ hs).mul
        ((Real.continuous_const_rpow hx.ne').continuousAt.sub continuousAt_const)
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with r hr
    exact ite_eq_right hr

theorem winSlope_strict {x y : ℝ} (hx : 0 < x) (h : x < y) (s : ℝ) :
    winSlope x s < winSlope y s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [winSlope, winSlope, ite_eq_right hneg.ne, ite_eq_right hneg.ne]
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hx h hneg) _)
      (inv_lt_zero.mpr hneg)
  · simpa only [winSlope, ite_true] using Real.log_lt_log hx h
  · rw [winSlope, winSlope, ite_eq_right hpos.ne', ite_eq_right hpos.ne']
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.rpow_lt_rpow hx.le h hpos) _)
      (inv_pos.mpr hpos)

theorem winSlope_gap {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s ∈ Set.Icc (-1:ℝ) 1 → |s-t| < δ →
      winSlope x s ≤ winSlope y t := by
  have hy := winSlope_cont (hx.trans h)
  have hne : (Icc (-1:ℝ) 1).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn hne
    (hy.sub (winSlope_cont hx)).continuousOn
  have hp := sub_pos.mpr (winSlope_strict hx h u)
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hy.continuousOn (s := Icc (-2:ℝ) 2))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc _ hp
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro s t hs hst
  have hm : winSlope y u - winSlope x u ≤ winSlope y s - winSlope x s := hu hs
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨hsδ,hs'⟩ := lt_min_iff.mp hst
  obtain ⟨ha,hb⟩ := abs_lt.mp hs'
  have h₁ : s ∈ Icc (-2:ℝ) 2 := ⟨by linarith, by linarith⟩
  have h₂ : t ∈ Icc (-2:ℝ) 2 := ⟨by linarith, by linarith⟩
  have hh := hd s h₁ t h₂ (by rwa [Real.dist_eq])
  rw [Real.dist_eq, abs_lt] at hh
  linarith only [hh.2,hm]

end QuantumCommon
