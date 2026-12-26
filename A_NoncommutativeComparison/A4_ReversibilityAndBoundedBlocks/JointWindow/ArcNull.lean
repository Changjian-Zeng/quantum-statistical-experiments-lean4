import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Complex Set
open scoped ComplexConjugate Real ENNReal

theorem arc_null_integral {s : Set ℝ} (hs : volume s = 0) :
    (∫ x in Ioo (-(1:ℝ)/4) (1/4), s.indicator (fun _ => (1 : ℝ)) (rightArc x)) = 0 := by
  let D := s.indicator (fun _ => (1 : ℝ))
  let w (u : ℝ) := jacCos (arcInverse u) / 4
  have he := arc_weighted_substitution (w := w) (h := fun _ => 1)
    (d := fun x => 4 / jacCos x) measurableSet_Ioo rightArc_bij rightArc_deriv
    (fun x hx => div_pos (by norm_num) (jacCos_pos x hx)) (by
      intro x hx
      unfold w
      rw [arcInverse_rightArc hx]
      have hp := jacCos_pos x hx
      field_simp) D
  have hz : (∫ u, w u • D u) = 0 := by
    apply integral_eq_zero_of_ae
    have h : ∀ᵐ u : ℝ, u ∉ s := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hs
    filter_upwards [h] with u hu
    simp only [D, indicator_of_notMem hu, smul_zero, Pi.zero_apply]
  simpa only [one_smul] using he.2.trans hz

theorem arc_height_mirror (t : BoundaryCircle) : circleHeight (mirrorPoint t) = circleHeight t := by
  simp only [circleHeight, mirror_character, boundaryHeight, neg_im, conj_im, neg_neg]

theorem height_preimage_null {s : Set ℝ} (hs : volume s = 0) :
    circleLaw (circleHeight ⁻¹' s) = 0 := by
  obtain ⟨N, hn, hm, hz⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null (preimage_mono hn) ?_
  have hc : Measurable circleHeight := boundaryHeight_measurable.comp (fourier 1).continuous.measurable
  have hN := hm.preimage hc
  let g := (circleHeight ⁻¹' N).indicator (fun _ => (1 : ℝ))
  have hg : Integrable g circleLaw := (integrable_const _).indicator hN
  have e (t : BoundaryCircle) : g t = N.indicator (fun _ => (1 : ℝ)) (circleHeight t) := by
    by_cases h : circleHeight t ∈ N
    · exact (indicator_of_mem (show t ∈ circleHeight ⁻¹' N from h) _).trans
        (indicator_of_mem h (fun _ => (1 : ℝ))).symm
    · exact (indicator_of_notMem (show t ∉ circleHeight ⁻¹' N from h) _).trans
        (indicator_of_notMem h (fun _ => (1 : ℝ))).symm
  apply (measureReal_eq_zero_iff (measure_ne_top circleLaw _)).mp
  rw [← integral_indicator_one hN]
  change (∫ t, g t ∂circleLaw) = 0
  rw [circle_arc_fold hg]
  simp_rw [e, arc_height_mirror, ← two_mul]
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (arc_null_integral hz)

theorem height_pullback_ae {P : ℝ → Prop} (h : ∀ᵐ u : ℝ, P u) :
    ∀ᵐ t ∂circleLaw, P (circleHeight t) :=
  ae_iff.mpr (height_preimage_null (ae_iff.mp h))

theorem arc_height_re_ne {t : BoundaryCircle} (ht : circleHeight t ≠ 0) :
    (fourier 1 t).re ≠ 0 := by
  intro he
  have hn : Complex.normSq (fourier 1 t) = 1 := by
    rw [normSq_eq_norm_sq, circle_first_norm, one_pow]
  rw [normSq_apply, he, zero_mul, zero_add, ← sq] at hn
  apply ht
  rcases sq_eq_one_iff.mp hn with h | h <;> simp [circleHeight, boundaryHeight, h, -fourier_apply]

theorem arc_height_edges {t : BoundaryCircle} (ht : circleHeight t ≠ 0) :
    fourier 1 t = stripCoordinate (1 + I * circleHeight t) ∨
    fourier 1 t = stripCoordinate (-1 + I * circleHeight t) := by
  let u := circleHeight t
  rcases (arc_height_re_ne ht).lt_or_gt with hn | hp
  · right
    let w := stripCoordinate (-1 + I * u)
    have hm (z : ℂ) : boundaryHeight (-conj z) = boundaryHeight z := by simp [boundaryHeight]
    have he : -conj (fourier 1 t) = -conj w := by
      apply right_height_injective
      · rw [norm_neg, norm_conj, circle_first_norm]
      · rw [norm_neg, norm_conj, stripCoordinate_left]
      · rw [neg_re, conj_re]
        exact neg_pos.mpr hn
      · rw [neg_re, conj_re]
        exact neg_pos.mpr (strip_height_left u).1
      · rw [hm, hm]
        exact (strip_height_left u).2.symm
    exact (starRingEnd ℂ).injective (neg_injective he)
  · exact Or.inl (right_height_injective (circle_first_norm t) (stripCoordinate_right u)
      hp (strip_height u).1 (strip_height u).2.symm)

theorem real_edges_ae {P : BoundaryCircle → Prop}
    (h : ∀ᵐ u : ℝ, ∀ t : BoundaryCircle,
      fourier 1 t = stripCoordinate (1 + I * u) ∨
      fourier 1 t = stripCoordinate (-1 + I * u) → P t) :
    ∀ᵐ t ∂circleLaw, P t := by
  have h₀ : ∀ᵐ u : ℝ, u ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [height_pullback_ae h, height_pullback_ae h₀] with t ht hn
  exact ht t (arc_height_edges hn)

end LieMemory
