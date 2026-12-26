import QuantumCommon.PhaseRectangle

noncomputable section
namespace QuantumCommon
open Real

variable {c s a x y X Y : ℝ}

private theorem phase_shift_mvt (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s a) (hd : 0 < phaseDeficit c s x y)
    (hx : X ∈ Set.Icc a x) (hy : Y ∈ Set.Icc a y) :
    ∃ u v : ℝ, (u,v) ∈ phaseRegion c s a ∧ u ∈ Set.Icc X x ∧ v ∈ Set.Icc Y y ∧
      phaseRate c s X Y - phaseRate c s x y =
        (x-X)*(-phaseSlopeX c s u v) + (y-Y)*(-phaseSlopeY c s u v) := by
  let f (t : ℝ) := X+t*(x-X)
  let g (t : ℝ) := Y+t*(y-Y)
  let F (t : ℝ) := phaseRate c s (f t) (g t)
  let dF (t : ℝ) := (x-X) * phaseSlopeX c s (f t) (g t) + (y-Y) * phaseSlopeY c s (f t) (g t)
  have hf (t : ℝ) : HasDerivAt f (x-X) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-X)).const_add X
  have hg (t : ℝ) : HasDerivAt g (y-Y) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (y-Y)).const_add Y
  have hfx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ∈ Set.Icc X x := by
    unfold f; constructor <;> nlinarith [ht.1,ht.2,hx.2]
  have hgy (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : g t ∈ Set.Icc Y y := by
    unfold g; constructor <;> nlinarith [ht.1,ht.2,hy.2]
  have hfg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (f t,g t) ∈ phaseRegion c s a :=
    phase_rectangle hc hs hp ⟨hx.1.trans (hfx t ht).1,(hfx t ht).2⟩
      ⟨hy.1.trans (hgy t ht).1,(hgy t ht).2⟩
  have hF (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (dF t) t :=
    phase_rate_path (hf t) (hg t) hc hs hu ha (hfg t ht)
      (hd.trans_le (phase_deficit_mono hc hs hp (hfx t ht).2 (hgy t ht).2).2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F dF zero_lt_one
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => hF t ⟨ht.1.le,ht.2.le⟩)
  have ht' := Set.Ioo_subset_Icc_self ht
  refine ⟨f t,g t,hfg t ht',hfx t ht',hgy t ht',?_⟩
  rw [show F 1 = phaseRate c s x y by simp [F,f,g],show F 0 = phaseRate c s X Y by simp [F,f,g],
    sub_zero,div_one] at he
  unfold dF at he
  linarith only [he]

theorem phase_shift_uniform (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ x y X Y : ℝ, (x,y) ∈ phaseRegion c s a → 0 < phaseDeficit c s x y →
      X ∈ Set.Icc a x → Y ∈ Set.Icc a y →
      l*√(phaseDeficit c s x y)*((x-X)+(y-Y)) ≤ phaseRate c s X Y - phaseRate c s x y ∧
      phaseRate c s X Y - phaseRate c s x y ≤ u*√(phaseDeficit c s X Y)*((x-X)+(y-Y)) := by
  obtain ⟨l,u,hl,hu',h₁⟩ := phase_slope_x_uniform hc hs ha
  obtain ⟨m,v,hm,hv,h₂⟩ := phase_slope_y_uniform hc hs hu ha
  refine ⟨min l m, max u v, lt_min hl hm, lt_max_of_lt_left hu', fun x y X Y hp hd hx hy => ?_⟩
  obtain ⟨p,q,hpq,hp',hq',he⟩ := phase_shift_mvt hc hs hu ha hp hd hx hy
  have h₃ := sqrt_le_sqrt (phase_deficit_mono hc hs hp hp'.2 hq'.2).2
  have h₄ := sqrt_le_sqrt (phase_deficit_mono hc hs hpq hp'.1 hq'.1).2
  obtain ⟨hlx,hux⟩ := h₁ p q hpq
  obtain ⟨hly,huy⟩ := h₂ p q hpq
  rw [he,mul_add (min _ _ * _),mul_add (max _ _ * _),mul_comm (x-X),mul_comm (y-Y)]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_right
      ((mul_le_mul (min_le_left _ _) h₃ (sqrt_nonneg _) hl.le).trans hlx) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_right ((mul_le_mul (min_le_right _ _) h₃ (sqrt_nonneg _) hm.le).trans hly)
        (sub_nonneg.mpr hy.2))
  · have hm' := hu'.le.trans (le_max_left u v)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (hux.trans (mul_le_mul (le_max_left _ _) h₄ (sqrt_nonneg _) hm')) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_right (huy.trans (mul_le_mul (le_max_right _ _) h₄ (sqrt_nonneg _) hm'))
        (sub_nonneg.mpr hy.2))

end QuantumCommon
