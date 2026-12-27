import AcoTEntries

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem step_gt_two {q : ℕ} (hq : 2 ≤ q) : 1 < stepBase q := by
  have h : 0 < q := by omega
  exact lt_add_of_pos_right _ (by positivity)

theorem slice_bounds_two {q : ℕ} (hq : 2 ≤ q) : 2 < sliceBase q ∧ sliceBase q < 3 := by
  by_cases he : q = 2
  · subst q; norm_num
  exact slice_bounds (by omega)

theorem slice_irrat {q : ℕ} (hq : 2 ≤ q) :
    Irrational (Real.log 5 / Real.log (sliceBase q)) :=
  log_five_irrational (slice_bounds_two hq).1 (slice_bounds_two hq).2 (slice_rational q)

theorem slice_log (p : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    Real.log (stepBase q ^ p) / Real.log (sliceBase q) = (p:ℝ)/q :=
  log_ratio_pow (step_gt_two hq) p q (by omega)

theorem slice_power (p : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    sliceBase q ^ ((p:ℝ)/q) = stepBase q ^ p := by
  have hu : 1 < sliceBase q := (by norm_num : (1:ℝ)<2).trans (slice_bounds_two hq).1
  have hw := zero_lt_one.trans (step_gt_two hq)
  rw [← slice_log p hq]
  exact Real.rpow_logb (zero_lt_one.trans hu) hu.ne' (pow_pos hw p)

theorem slice_inverse_power (p : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    sliceBase q ^ (-((p:ℝ)/q)) = ((q:ℝ)/(q+1))^p := by
  have hu := (show (0:ℝ)<2 by norm_num).trans (slice_bounds_two hq).1
  have hp : 0 < q := by omega
  rw [Real.rpow_neg hu.le,slice_power p hq,←inv_pow]
  have he : (stepBase q)⁻¹ = (q:ℝ)/(q+1) := by
    change (1 + 1/(q:ℝ))⁻¹ = _
    rw [← div_self (show (q:ℝ) ≠ 0 by positivity)]
    field_simp
  rw [he]

theorem rational_slice (p : ℕ) {q : ℕ} (_hq : 2 ≤ q) :
    RatPoint (sliceBase q,stepBase q ^ p) := by
  obtain ⟨a,ha⟩ := step_rational q
  change RatPoint (stepBase q ^ q,stepBase q ^ p)
  rw [←ha]
  exact rat_point_pow a p q

theorem slice_entries (p : ℕ) {q : ℕ} (hq : 2 ≤ q)
    (d r : Bool) (i j : Site) :
    ∃ a : ℚ, (a:ℂ) = (experiment (sliceBase q) (stepBase q ^ p) d r) i j :=
  rational_entries ((show (0:ℝ)<2 by norm_num).trans (slice_bounds_two hq).1)
    (pow_pos (zero_lt_one.trans (step_gt_two hq)) p) (rational_slice p hq) d r i j

end ArithmeticCriticalObstruction

