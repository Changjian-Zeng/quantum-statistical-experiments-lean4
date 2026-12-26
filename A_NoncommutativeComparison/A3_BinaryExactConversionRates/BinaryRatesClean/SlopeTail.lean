import SphereData

noncomputable section
namespace CircleLimits
open Filter

theorem slope_origin {f : ℝ → ℝ} (h : ConcaveOn ℝ (Set.Ici 0) f)
    (lo : ∃ b : ℝ, ∀ᶠ t in atTop, b ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t := by
  by_contra! bad
  obtain ⟨b, hb⟩ := lo
  obtain ⟨r, ⟨a, d⟩, br⟩ := (((eventually_gt_atTop t).and
    (eventually_gt_atTop ((f 0 - b) * t / (f 0 - f t)))).and hb).exists
  have rp := ht.trans_lt a
  have lt := (div_lt_iff₀ (sub_pos.mpr bad)).mp d
  have u := div_nonneg ht rp.le
  have v := sub_nonneg.mpr ((div_le_one rp).mpr a.le)
  have e := h.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr rp.le) v u
    (sub_add_cancel 1 (t / r))
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    div_mul_cancel₀ _ rp.ne'] at e
  have q := (add_le_add_right (mul_le_mul_of_nonneg_left br u) ((1 - t / r) * f 0)).trans e
  field_simp at q
  linarith only [lt, q]

theorem slope_tail {f : ℝ → ℝ} {U : ℝ} (h : ConcaveOn ℝ (Set.Ici 0) f)
    (lo : ∃ b : ℝ, ∀ᶠ t in atTop, b ≤ f t)
    (up : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, f t ≤ U + ε) : f 0 ≤ U := by
  by_contra! bad
  obtain ⟨t, ht, e⟩ := ((eventually_ge_atTop 0).and
    (up ((f 0 - U) / 2) (by linarith))).exists
  linarith only [bad, slope_origin h lo ht, e]

end CircleLimits

#print axioms CircleLimits.slope_origin
#print axioms CircleLimits.slope_tail
