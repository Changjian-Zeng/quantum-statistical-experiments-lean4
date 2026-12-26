import LatticeReturn.RateSlope
import LatticeReturn.FarLimits

noncomputable section
namespace LatticeReturn
open Real Filter Topology Set

private theorem scaled_rate (E : Step) {t a n : ℝ} (ht : 0 < t) (hn : 0 < n)
    (he : n * E.mu t = a) :
    (a^2 / n) * E.rateRatio t = t*a - n*E.G t := by
  rw [← he,Step.rateRatio]
  have hμ := E.mu_positive ht
  field_simp

theorem rate_gap {C D : Step} {J : ℝ} (h : Contact C D J) (d : ℕ)
    (N : ℕ → ℕ) (a : ℕ → ℤ) (hn : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => (a n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
    (hx : Tendsto (fun n => (a n:ℝ)/√(N n:ℝ)) atTop atTop) :
    ∃ t u : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (N n:ℝ) * C.mu (t n) = a n) ∧
      (∀ᶠ n in atTop, ((N n-d:ℕ):ℝ) * D.mu (u n) = a n) ∧
      Tendsto (fun n => (t n * a n - (N n:ℝ) * C.G (t n)) -
        (u n * a n - ((N n-d:ℕ):ℝ) * D.G (u n))) atTop atTop := by
  let M := fun n => N n - d
  have hm : Tendsto M atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have hN := (Far.real_top hn).eventually (eventually_gt_atTop 0)
  have hM := (Far.real_top hm).eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ n in atTop, 0 < (a n:ℝ) := by
    filter_upwards [hx.eventually (eventually_gt_atTop (0:ℝ)),hN] with n hA hN'
    simpa only [zero_mul] using (lt_div_iff₀ (sqrt_pos.mpr hN')).mp hA
  have hr : Tendsto (fun n => (N n:ℝ)/(M n:ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using (Far.ratio_diff hn d).inv₀ one_ne_zero
  have ha' : Tendsto (fun n => (a n:ℝ)/(M n:ℝ)) atTop (𝓝 0) := by
    have ht := ha.mul hr
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards [hN] with n hh
    exact div_mul_div_cancel₀ hh.ne'
  obtain ⟨t,ht,hct⟩ := C.inverse_near_zero ha
    ((hpos.and hN).mono fun _ hh => div_pos hh.1 hh.2)
  obtain ⟨u,hu,hdu⟩ := D.inverse_near_zero ha'
    ((hpos.and hM).mono fun _ hh => div_pos hh.1 hh.2)
  have h₁ : ∀ᶠ n in atTop, (N n:ℝ) * C.mu (t n) = a n := by
    filter_upwards [hN,hct] with n hh he
    rw [he,mul_div_cancel₀ _ hh.ne']
  have h₂ : ∀ᶠ n in atTop, (M n:ℝ) * D.mu (u n) = a n := by
    filter_upwards [hM,hdu] with n hh he
    rw [he,mul_div_cancel₀ _ hh.ne']
  refine ⟨t,u,ht.mono_right nhdsWithin_le_nhds,hu.mono_right nhdsWithin_le_nhds,h₁,h₂,?_⟩
  have hratio := (C.rateRatio_zero.comp ht).sub (hr.mul (D.rateRatio_zero.comp hu))
  rw [one_mul] at hratio
  have hgap : 0 < 1/(2*C.variance 0) - 1/(2*D.variance 0) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (mul_pos (by norm_num) (C.variance_pos 0))
      (mul_lt_mul_of_pos_left h.spread (by norm_num)))
  have hx' : Tendsto (fun n => (a n:ℝ)^2 / (N n:ℝ)) atTop atTop := by
    have hs := (tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hx
    simpa only [Function.comp_def,div_pow,sq_sqrt (Nat.cast_nonneg _)] using hs
  apply (hx'.atTop_mul_pos hgap hratio).congr'
  filter_upwards [hN,hM,h₁,h₂,ht.eventually self_mem_nhdsWithin,
    hu.eventually self_mem_nhdsWithin] with n hN' hM' he hf ht' hu'
  change (a n:ℝ)^2 / (N n:ℝ) * (C.rateRatio (t n) - (N n:ℝ) / M n * D.rateRatio (u n)) =
    t n * a n - (N n:ℝ) * C.G (t n) - (u n * a n - (M n:ℝ) * D.G (u n))
  rw [mul_sub,← mul_assoc _ ((N n:ℝ)/M n),div_mul_div_cancel₀ hN'.ne',
    scaled_rate C ht' hN' he,scaled_rate D hu' hM' hf]

end LatticeReturn
