import Mathlib

namespace AnchorRates

open Filter Topology Real

def ResetTest (p a b r C : ℝ) : Prop :=
  let x := (b ^ (1 - p) + C * exp (r * (1 - p))) / (1 + C) ^ p
  let y := (a + C) ^ (1 - p)
  (1 < p → x ≤ y) ∧ (p < 1 → y ≤ x)

theorem reset_quotient (p b r : ℝ) {C : ℝ} (hc : 0 < C) :
    (b ^ (1 - p) + C * exp (r * (1 - p))) / (1 + C) ^ p / C ^ (1 - p) =
    (b ^ (1 - p) / C + exp (r * (1 - p))) / (1 / C + 1) ^ p := by
  rw [Real.rpow_sub hc, Real.rpow_one, div_div_div_comm, add_div,
    mul_div_cancel_left₀ _ hc.ne', ← Real.div_rpow (by positivity) hc.le, add_div 1 C C,
    div_self hc.ne']

theorem reset_target (p : ℝ) {a C : ℝ} (ha : 0 ≤ a) (hc : 0 < C) :
    (a + C) ^ (1 - p) / C ^ (1 - p) = (a / C + 1) ^ (1 - p) := by
  rw [← Real.div_rpow (by positivity) hc.le, add_div, div_self hc.ne']

theorem reset_limit (p : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ C : ℝ in atTop, ResetTest p a b r C := by
  have divLim (x : ℝ) : Tendsto (fun C : ℝ => x / C) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have sumLim (x y : ℝ) : Tendsto (fun C : ℝ => x / C + y) atTop (𝓝 y) := by
    simpa only [zero_add] using (divLim x).add (tendsto_const_nhds (x := y))
  have powLim (x y : ℝ) : Tendsto (fun C : ℝ => (x / C + 1) ^ y) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using (sumLim x 1).rpow_const (p := y) (Or.inl one_ne_zero)
  have lhs : Tendsto (fun C : ℝ =>
      (b ^ (1 - p) / C + exp (r * (1 - p))) / (1 / C + 1) ^ p)
      atTop (𝓝 (exp (r * (1 - p)))) := by
    simpa only [div_one] using! (sumLim (b ^ (1 - p)) (exp (r * (1 - p)))).div
      (powLim 1 p) one_ne_zero
  rcases lt_trichotomy 1 p with h | h | h
  · have lt : exp (r * (1 - p)) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg hr (sub_neg.mpr h))
    filter_upwards [eventually_gt_atTop (0 : ℝ), lhs.eventually_lt (powLim a (1 - p)) lt]
      with C hc hl
    refine ⟨fun _ => ?_, fun h' => (h.not_ge h'.le).elim⟩
    apply (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hc (1 - p))).mp
    rw [reset_quotient p b r hc, reset_target p ha hc]
    exact hl.le
  · subst p
    exact Eventually.of_forall fun _ => ⟨fun h' => (lt_irrefl _ h').elim,
      fun h' => (lt_irrefl _ h').elim⟩
  · have lt : 1 < exp (r * (1 - p)) := Real.one_lt_exp_iff.mpr
      (mul_pos hr (sub_pos.mpr h))
    filter_upwards [eventually_gt_atTop (0 : ℝ), (powLim a (1 - p)).eventually_lt lhs lt]
      with C hc hl
    refine ⟨fun h' => (h.not_ge h'.le).elim, fun _ => ?_⟩
    apply (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hc (1 - p))).mp
    rw [reset_quotient p b r hc, reset_target p ha hc]
    exact hl.le

theorem reset_uniform {I : Type*} [Finite I] (p : I → ℝ) (k r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ (∀ i, ResetTest (p i) (exp k) 1 r C) ∧
      (∀ i, ResetTest (p i) 1 (exp (-k)) r C) := by
  have up : ∀ᶠ C : ℝ in atTop, ∀ i, ResetTest (p i) (exp k) 1 r C :=
    eventually_all.mpr fun i => reset_limit (p i) (exp_pos k).le 1 hr
  have lo : ∀ᶠ C : ℝ in atTop, ∀ i, ResetTest (p i) 1 (exp (-k)) r C :=
    eventually_all.mpr fun i => reset_limit (p i) zero_le_one (exp (-k)) hr
  exact ((eventually_gt_atTop (0 : ℝ)).and (up.and lo)).exists

end AnchorRates

#print axioms AnchorRates.ResetTest
#print axioms AnchorRates.reset_quotient
#print axioms AnchorRates.reset_target
#print axioms AnchorRates.reset_limit
#print axioms AnchorRates.reset_uniform
