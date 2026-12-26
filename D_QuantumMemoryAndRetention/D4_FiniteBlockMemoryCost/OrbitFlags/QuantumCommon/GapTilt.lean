import QuantumCommon.CarryTrace

/-! Exponential moments inside a single interval of slopes. -/
namespace QuantumCommon
open Real

private theorem gap_affine_exp (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp ((1 - t) * a + t * b) ≤ (1 - t) * exp a + t * exp b := by
  let y := (1 - t) * a + t * b
  have he (x : ℝ) : (x - y + 1) * exp y ≤ exp x := by
    simpa only [← Real.exp_add, sub_add_cancel] using
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x - y)) (Real.exp_pos y).le
  have h : (1 - t) * (a - y + 1) + t * (b - y + 1) = 1 := by unfold y; ring
  have hh := add_le_add (mul_le_mul_of_nonneg_left (he a) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (he b) ht)
  rwa [← mul_assoc, ← mul_assoc t, ← add_mul, h, one_mul] at hh

private theorem gap_anchor (s e d t : ℝ) (hs : 0 < s) (hs' : s < 1)
    (he : e = min s (1 - s)) (ht : t ≤ s + e) :
    ∃ h : ℝ, ∀ x : ℝ, d ≤ x → x ≤ d + 1 / e →
      s * d + t * (h - d) ≤ 2 + s * x ∧
      s * d + t * (h - d) - h + x ≤ 2 + s * x := by
  have ep : 0 < e := he.symm ▸ lt_min hs (sub_pos.mpr hs')
  have eq : e * (1 / e) = 1 := by field_simp
  by_cases h : s ≤ 1 - s
  · have hse := he.trans (min_eq_left h)
    have ht' : t ≤ 2 * e := by linarith
    have hw := mul_le_mul_of_nonneg_right ht' (one_div_pos.mpr ep).le
    refine ⟨d + 1 / e, fun x hx hy => ?_⟩
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    constructor <;> nlinarith only [eq, hw, hx', hy]
  · have hse := he.trans (min_eq_right (le_of_not_ge h))
    refine ⟨d, fun x hx hy => ?_⟩
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    have hy' := mul_le_mul_of_nonneg_left hy (sub_pos.mpr hs').le
    rw [hse] at eq hy'
    constructor <;> nlinarith only [eq, hx', hy']

private theorem gap_piece {I B : Type} [Fintype I] (T : Finset B) (w z : I → ℝ)
    (p l : B → ℝ) (s e d : ℝ) (hs : 0 < s) (ht : s < 1) (he : e = min s (1 - s))
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ b ∈ T, 0 ≤ p b)
    (hl : ∀ b ∈ T, d ≤ l b ∧ l b ≤ d + 1 / e)
    (h0 : ∑ i, w i = ∑ b ∈ T, p b)
    (h1 : ∑ i, w i * exp (z i) = ∑ b ∈ T, p b * exp (l b))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht2 : t ≤ s + e) :
    ∑ i, w i * exp (s * z i + (t - s) * (z i - d)) ≤
      exp 2 * ∑ b ∈ T, p b * exp (s * l b) := by
  obtain ⟨h, hh⟩ := gap_anchor s e d t hs ht he ht2
  let u := s * d + t * (h - d)
  let a := (1 - t) * exp u
  let c := t * exp (u - h)
  have ha (x : ℝ) : exp (s * x + (t - s) * (x - d)) ≤ a + exp x * c := by
    have hx : s * x + (t - s) * (x - d) = (1 - t) * u + t * (u - h + x) := by
      unfold u
      ring
    rw [hx]
    refine (gap_affine_exp u (u - h + x) t ht0 ht1).trans_eq ?_
    rw [Real.exp_add (u - h) x]
    unfold a c
    ring
  have hb (b : B) (hB : b ∈ T) : a + exp (l b) * c ≤ exp 2 * exp (s * l b) := by
    obtain ⟨hA, hC⟩ := hh (l b) (hl b hB).1 (hl b hB).2
    have hx := add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hC) ht0)
    calc
      _ = (1 - t) * exp u + t * exp (u - h + l b) := by
        rw [Real.exp_add (u - h) (l b)]
        unfold a c
        ring
      _ ≤ _ := hx
      _ = _ := by rw [Real.exp_add]; ring
  calc
    _ ≤ ∑ i, (w i * a + w i * exp (z i) * c) := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (ha (z i)) (hw i)).trans_eq (by ring)
    _ = ∑ b ∈ T, (p b * a + p b * exp (l b) * c) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, h1]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hB
      calc
        _ = p b * (a + exp (l b) * c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb b hB) (hp b hB)
        _ = _ := by ring

/-- Matching the total weight and the first exponential moment controls
the absolute deviation after tilting. The constant is uniform in the tilt. -/
theorem gap_tilt {I B : Type} [Fintype I] (T : Finset B) (w z : I → ℝ)
    (p l : B → ℝ) (s e d : ℝ) (hs : 0 < s) (ht : s < 1) (he : e = min s (1 - s))
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ b ∈ T, 0 ≤ p b)
    (hl : ∀ b ∈ T, d ≤ l b ∧ l b ≤ d + 1 / e)
    (h0 : ∑ i, w i = ∑ b ∈ T, p b)
    (h1 : ∑ i, w i * exp (z i) = ∑ b ∈ T, p b * exp (l b)) :
    ∑ i, w i * exp (s * z i) * exp (e * |z i - d|) ≤
      (2 * exp 2) * ∑ b ∈ T, p b * exp (s * l b) := by
  have ep : 0 < e := he.symm ▸ lt_min hs (sub_pos.mpr ht)
  have es : e ≤ s := he.le.trans (min_le_left _ _)
  have et : e ≤ 1 - s := he.le.trans (min_le_right _ _)
  have H := gap_piece T w z p l s e d hs ht he hw hp hl h0 h1
  have hplus := H (s + e) (by linarith) (by linarith) le_rfl
  have hminus := H (s - e) (by linarith) (by linarith) (by linarith)
  rw [two_mul, add_mul]
  refine le_trans ?_ (add_le_add hplus hminus)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, ← Real.exp_add]
  by_cases h : 0 ≤ z i - d
  · rw [abs_of_nonneg h, add_sub_cancel_left]
    exact le_add_of_nonneg_right (mul_nonneg (hw i) (Real.exp_pos _).le)
  · rw [abs_of_neg (lt_of_not_ge h), show s - e - s = -e by ring, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (mul_nonneg (hw i) (Real.exp_pos _).le)

end QuantumCommon
