import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon

set_option maxHeartbeats 1800000

private def w8Quad (a b c x y : ℝ) := a + b * (x+y) + c*x*y

/-- The three Bernstein coefficients control the full closed interval. -/
private theorem w8Positive {l r u a b c : ℝ} (hl : l ≤ u) (hr : u ≤ r) (hlr : l < r)
    (h : 0 < w8Quad a b c l l ∧ 0 < w8Quad a b c l r ∧ 0 < w8Quad a b c r r) :
    0 < w8Quad a b c u u := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have eq : (r-l)^2 * w8Quad a b c u u =
      ((r-u)^2 * w8Quad a b c l l + (u-l)^2 * w8Quad a b c r r) +
      2*(r-u)*(u-l) * w8Quad a b c l r := by
    unfold w8Quad
    ring
  have h₄ : 0 ≤ r-u := sub_nonneg.mpr hr
  have h₅ : 0 ≤ u-l := sub_nonneg.mpr hl
  have h₆ : 0 < (r-l)^2 := pow_pos (sub_pos.mpr hlr) _
  apply pos_of_mul_pos_right _ h₆.le
  rw [eq]
  apply add_pos_of_pos_of_nonneg _ (by positivity)
  rcases lt_or_eq_of_le hr with hlt | heq
  · have : 0 < r-u := sub_pos.mpr hlt
    positivity
  · have : 0 < u-l := sub_pos.mpr (heq.symm ▸ hlr)
    positivity

/-- Use t = 1 on the lower side and t = -1 on the upper side. -/
private def w8Gap (d k a b c e p s t : ℝ) : ℝ → ℝ → ℝ :=
  w8Quad (t * (p*d - (a+b*s))) (t * (p*d*k - p*(a+b*s) - (c+e*s))/2)
    (-t * p * (c+e*s))

private theorem w8Gap_id (d k a b c e p s t u : ℝ) :
    u * w8Gap d k a b c e p s t u u =
    t * (p*u * (d*(1+k*u)) - (u*(a+c*u) + u*(b+e*u)*s) * (1+p*u)) := by
  unfold w8Gap w8Quad
  ring

private def w8Check (l r d k a b c e p s t : ℝ) : Prop :=
  0 < w8Gap d k a b c e p s t l l ∧ 0 < w8Gap d k a b c e p s t l r ∧
    0 < w8Gap d k a b c e p s t r r

private theorem w8Row {u l r : ℝ} (hu : 0 < u) (hl : l ≤ u) (hr : u ≤ r)
    (z d k a b c e : ℝ) (hlr : l < r) (hz : 1/2 ≤ z) (hz' : z ≤ 2) (hz1 : 1 < z)
    (hd : 0 < d) (hk : 0 ≤ k) (he : e ≤ 0) (hbe : 0 < b + e*r)
    (h : ∀ i : ℕ, i ≤ 8 →
      w8Check l r d k a b c e (2^i) ((z^i-1)/(z-1)) 1 ∧
      w8Check l r d k a b c e (2^i) ((z^(i+1)-1)/(z-1)) (-1)) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  have hb : 0 < b + e*u := hbe.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hr he) b)
  have hden : 0 < d*(1+k*u) := by positivity
  refine ⟨z, u*(a+c*u)/(d*(1+k*u)), u*(b+e*u)/(d*(1+k*u)), hz, hz',
    div_pos (mul_pos hu hb) hden, ?_⟩
  have hg (i : ℕ) : (z^i-1)/(z-1) = binSum z i := by
    apply (div_eq_iff (sub_ne_zero.mpr hz1.ne')).mpr
    rw [binSum_power]
    ring
  intro i hi
  obtain ⟨h₁,h₂⟩ := h i hi
  rw [hg] at h₁ h₂
  have sign {p s t : ℝ} (hh : w8Check l r d k a b c e p s t) :
      0 < t * (p*u * (d*(1+k*u)) - (u*(a+c*u) + u*(b+e*u)*s) * (1+p*u)) := by
    rw [← w8Gap_id]
    apply mul_pos hu
    unfold w8Check w8Gap at hh
    unfold w8Gap
    exact w8Positive hl hr hlr hh
  have hp : 0 < 1+(2:ℝ)^i*u := by positivity
  dsimp only [binG]
  rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, ← add_div,
    div_lt_div_iff₀ hden hp, div_lt_div_iff₀ hp hden]
  constructor
  · simpa only [one_mul, sub_pos] using sign h₁
  · simpa only [neg_one_mul, neg_sub, sub_pos] using sign h₂

private theorem w8First {u : ℝ} (hu : 0 < u) (hr : u ≤ 1/128) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  refine w8Row hu hu.le hr (7/4) 3 64 0 4 275 (-91) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  intro i hi
  interval_cases i <;> norm_num [w8Check, w8Gap, w8Quad]

private theorem w8Second {u : ℝ} (hu : 0 < u) (hl : 1/128 ≤ u) (hr : u ≤ 1/48) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  refine w8Row hu hl hr (7/5) 4 48 (-8) 11 470 (-80) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  intro i hi
  interval_cases i <;> norm_num [w8Check, w8Gap, w8Quad]

private theorem w8Third {u : ℝ} (hu : 0 < u) (hl : 1/48 ≤ u) (hr : u ≤ 1/32) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  refine w8Row hu hl hr (5/4) 1 4 (-3) 3 104 (-45) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  intro i hi
  interval_cases i <;> norm_num [w8Check, w8Gap, w8Quad]

private theorem w8Fourth {u : ℝ} (hu : 0 < u) (hl : 1/32 ≤ u) (hr : u ≤ 1/24) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  refine w8Row hu hl hr (9/8) 1 40 (-8) 6 173 (-33) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  intro i hi
  interval_cases i <;> norm_num [w8Check, w8Gap, w8Quad]

private theorem w8Fifth {u : ℝ} (hu : 0 < u) (hl : 1/24 ≤ u) (hr : u ≤ 1/16) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  refine w8Row hu hl hr (21/20) 1 56 (-13) 9 203 (-30) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  intro i hi
  interval_cases i <;> norm_num [w8Check, w8Gap, w8Quad]

/-- One common strict affine separation on the lower half of the eight-step window. -/
theorem winEight_low {u : ℝ} (hu : 0 < u) (hl : u ≤ 1/16) :
    WinBand 8 (fun i => binG (2^i * u)) := by
  rcases le_total u (1/128) with h | h₁
  · exact w8First hu h
  rcases le_total u (1/48) with h | h₂
  · exact w8Second hu h₁ h
  rcases le_total u (1/32) with h | h₃
  · exact w8Third hu h₂ h
  rcases le_total u (1/24) with h | h₄
  · exact w8Fourth hu h₃ h
  exact w8Fifth hu h₄ hl

end QuantumCommon
