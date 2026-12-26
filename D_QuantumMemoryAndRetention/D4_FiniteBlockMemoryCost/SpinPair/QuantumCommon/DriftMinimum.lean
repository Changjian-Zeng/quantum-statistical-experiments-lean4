import QuantumCommon.DriftStable

noncomputable section
namespace QuantumCommon

variable {G D : ℝ → ℝ} {a b r R μ : ℝ}

theorem drift_minimum (ha : |a-r| ≤ R) (hb : |b-r| ≤ R)
    (h : ∀ t, |t-r| ≤ R → ∃ d, HasDerivAt G d t ∧ 0 ≤ (t-a)*d) :
    G a ≤ G b := by
  have hd (t : ℝ) (ht : |t-r| ≤ R) :
      HasDerivAt G (deriv G t) t ∧ 0 ≤ (t-a)*deriv G t := by
    obtain ⟨d,he,hs⟩ := h t ht
    rw [he.deriv]
    exact ⟨he,hs⟩
  have hm (x y : ℝ) (hx : |x-r| ≤ R) (hy : |y-r| ≤ R) (hxy : x < y) :
      ∃ t ∈ Set.Ioo x y, 0 ≤ (t-a)*((G y-G x)/(y-x)) := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope G (deriv G) hxy
      (fun z hz => (hd z (drift_between hx hy hz)).1.continuousAt.continuousWithinAt)
      (fun z hz => (hd z (drift_between hx hy ⟨hz.1.le,hz.2.le⟩)).1)
    exact ⟨t,ht,he ▸ (hd t (drift_between hx hy ⟨ht.1.le,ht.2.le⟩)).2⟩
  rcases lt_trichotomy a b with hlt|he|hgt
  · obtain ⟨t,ht,hs⟩ := hm _ _ ha hb hlt
    have hq := nonneg_of_mul_nonneg_right hs (sub_pos.mpr ht.1)
    rw [le_div_iff₀ (sub_pos.mpr hlt),zero_mul] at hq
    exact sub_nonneg.mp hq
  · exact le_of_eq (congrArg G he)
  · obtain ⟨t,ht,hs⟩ := hm _ _ hb ha hgt
    have hq : (G a-G b)/(a-b) ≤ 0 := by
      by_contra! hq
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) hq).not_ge hs
    rw [div_le_iff₀ (sub_pos.mpr hgt),zero_mul] at hq
    exact sub_nonpos.mp hq

theorem drift_quadratic (ha : |a-r| ≤ R) (hb : |b-r| ≤ R)
    (h : ∀ t, |t-r| ≤ R → HasDerivAt G (D t) t)
    (hd : ∀ t, |t-r| ≤ R → ∃ d, HasDerivAt D d t ∧ μ ≤ d)
    (he : D a = 0) : μ/2*(b-a)^2 ≤ G b-G a := by
  let F := fun t => G t - μ/2*(t-a)^2
  have hmin : F a ≤ F b := by
    apply drift_minimum ha hb
    intro t ht
    refine ⟨D t - μ*(t-a),?_,?_⟩
    · convert (h t ht).sub (((((hasDerivAt_id' t).sub_const a).pow 2)).const_mul (μ/2)) using 1
      ring
    · rcases le_total a t with hl|hl
      · have hs := drift_strong hd ha ht hl
        rw [he,sub_zero] at hs
        exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs)
      · have hs := drift_strong hd ht ha hl
        rw [he] at hs
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (by linarith)
  unfold F at hmin
  linarith only [hmin]

end QuantumCommon
