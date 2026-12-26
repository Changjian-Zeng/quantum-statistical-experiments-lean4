import LabelApprox

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory

theorem ratio_point {f g t K : ℝ} (u : ℝ) (q : 0 ≤ g) (p : 0 < t)
    (k : 0 ≤ K) (h : g ≤ K * t) :
    f * g / (max u 0 + t) ≤ g + K * ‖f - u‖ := by
  let r := max u 0 + t
  have tr : t ≤ r := le_add_of_nonneg_left (le_max_right _ _)
  have x : f ≤ r + ‖f - u‖ := by
    rw [Real.norm_eq_abs]
    unfold r
    linarith only [le_abs_self (f - u), le_max_left u 0, p]
  have y := h.trans (mul_le_mul_of_nonneg_left tr k)
  apply (div_le_iff₀ (p.trans_le tr)).mpr
  calc
    f * g ≤ (r + ‖f - u‖) * g := mul_le_mul_of_nonneg_right x q
    _ ≤ r * g + ‖f - u‖ * (K * r) := by
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left y (norm_nonneg _)) _
    _ = (g + K * ‖f - u‖) * r := by ring

theorem approx_ratio_int (f g : (Unit → ℂ) → ℝ) (i : Integrable f (directions Unit))
    (j : Integrable g (directions Unit)) (p : ∀ w, 0 ≤ f w) (q : ∀ w, 0 ≤ g w)
    {C : ℝ} (h : ∀ᵐ w ∂directions Unit, g w ≤ C) (ε : ℝ) (e : 0 < ε) :
    ∃ r : (Unit → ℂ) → ℝ, Continuous r ∧ (∀ w, 0 < r w) ∧
      (∫ w, r w ∂directions Unit) ≤ (∫ w, f w ∂directions Unit) + ε ∧
      Integrable (fun w => f w * g w / r w) (directions Unit) ∧
      (∫ w, f w * g w / r w ∂directions Unit) ≤ (∫ w, g w ∂directions Unit) + ε := by
  let _ := directions_prob Unit
  let t := ε / 2
  have pt : 0 < t := half_pos e
  let K := max 1 (C / t)
  have k : 1 ≤ K := le_max_left _ _
  have pk : 0 < K := one_pos.trans_le k
  have b : C ≤ K * t := (div_le_iff₀ pt).mp (le_max_right _ _)
  obtain ⟨F, a, fi⟩ := i.exists_boundedContinuous_integral_sub_le (div_pos pt pk)
  let r := fun w => max (F w) 0 + t
  let d := fun w => ‖f w - F w‖
  have c : Continuous r := (F.continuous.max continuous_const).add continuous_const
  have pr (w) : 0 < r w := add_pos_of_nonneg_of_pos (le_max_right _ _) pt
  have id : Integrable d (directions Unit) := (i.sub' fi).norm
  have small : K * (∫ w, d w ∂directions Unit) ≤ t := (le_div_iff₀' pk).mp a
  refine ⟨r, c, pr, ?_, ?_⟩
  · have ir : Integrable r (directions Unit) := shell_int fun _ _ => c.continuousAt
    have it : Integrable (fun _ : Unit → ℂ => t) (directions Unit) := integrable_const t
    have bound : (∫ w, r w ∂directions Unit) ≤ ∫ w, f w + d w + t ∂directions Unit := by
      refine integral_mono ir ((i.add id).add it) fun w => ?_
      change max (F w) 0 + t ≤ f w + d w + t
      refine add_le_add_left (max_le ?_ (add_nonneg (p w) (norm_nonneg _))) _
      rw [Real.norm_eq_abs]
      linarith only [neg_le_abs (f w - F w)]
    have iv : Integrable (fun w => f w + d w) (directions Unit) := i.add id
    rw [integral_add iv it, integral_add i id, integral_const, probReal_univ,
      one_smul] at bound
    have s : (∫ w, d w ∂directions Unit) ≤ t := a.trans (div_le_self pt.le k)
    unfold t at s bound
    linarith only [s,bound]
  have bound : ∀ᵐ w ∂directions Unit, f w * g w / r w ≤ g w + K * d w :=
    h.mono fun w hw => ratio_point (F w) (q w) pt pk.le (hw.trans b)
  have u : Integrable (fun w => g w + K * d w) (directions Unit) := j.add (id.const_mul K)
  have v : Integrable (fun w => f w * g w / r w) (directions Unit) := by
    refine u.mono' ((i.aemeasurable.mul j.aemeasurable).div
      c.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [bound] with w hw
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (p w) (q w)) (pr w).le)]
    exact hw
  refine ⟨v, (integral_mono_ae v u bound).trans ?_⟩
  rw [integral_add j (id.const_mul K), integral_const_mul]
  exact add_le_add_right (small.trans (half_le_self e.le)) _

theorem approx_ratio (f g : (Unit → ℂ) → ℝ) (i : Integrable f (directions Unit))
    (j : Integrable g (directions Unit)) (p : ∀ w, 0 ≤ f w) (q : ∀ w, 0 ≤ g w)
    {C : ℝ} (h : ∀ᵐ w ∂directions Unit, g w ≤ C) (ε : ℝ) (e : 0 < ε) :
    ∃ r : (Unit → ℂ) → ℝ, Continuous r ∧ (∀ w, 0 < r w) ∧
      (∫ w, r w ∂directions Unit) ≤ (∫ w, f w ∂directions Unit) + ε ∧
      (∫ w, f w * g w / r w ∂directions Unit) ≤ (∫ w, g w ∂directions Unit) + ε := by
  obtain ⟨r, c, a, b, _, t⟩ := approx_ratio_int f g i j p q h ε e
  exact ⟨r, c, a, b, t⟩

end CircleRead

#print axioms CircleRead.ratio_point
#print axioms CircleRead.approx_ratio_int
#print axioms CircleRead.approx_ratio
