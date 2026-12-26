import QuantumCommon.RiskData

/-! A single pair outcome splits into one main term and three side terms. -/
noncomputable section
namespace QuantumCommon

variable {O : Type} [Fintype O]

private theorem risk_min_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a + b) c ≤ min a c + min b c := by
  rcases le_total c a with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hb hc))
  rcases le_total c b with k | k
  · rw [min_eq_right k]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min ha hc))
  rw [min_eq_left h, min_eq_left k]
  exact min_le_left _ _

private theorem risk_four {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) :
    min (a + b) (c + e) ≤ (min a c + min a e) + (min b c + min b e) := by
  refine (risk_min_add ha hb (add_nonneg hc he)).trans (add_le_add ?_ ?_)
  · simpa only [min_comm a] using risk_min_add hc he ha
  · simpa only [min_comm b] using risk_min_add hc he hb

theorem risk_weights {v w : O → ℝ} (hv : ∑ t, v t = 1) (hw : ∑ t, w t = 1)
    (a b : ℝ) : ∑ t, min (a * v t) (b * w t) ≤ min a b := by
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ t, a * v t := Finset.sum_le_sum fun t _ => min_le_left _ _
      _ = _ := by rw [← Finset.mul_sum, hv, mul_one]
  · calc
      _ ≤ ∑ t, b * w t := Finset.sum_le_sum fun t _ => min_le_right _ _
      _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

theorem risk_main {d : ℕ} {δ Z V : ℝ} (hd : 0 < d) (hδ : 1 / (32 * (d : ℝ)) ≤ δ)
    (hz : 0 ≤ Z) (h : Z ≤ 2 * (2 / δ)^2 * V) : 2 * δ * Z ≤ 512 * (d : ℝ) * V := by
  have ht : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hv : 0 ≤ V := nonneg_of_mul_nonneg_right (hz.trans h) (by positivity)
  calc
    _ ≤ 2 * δ * (2 * (2 / δ)^2 * V) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 16 / δ * V := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hv
      rw [div_le_iff₀ ht]
      have h1 := (div_le_iff₀ (show 0 < 32 * (d : ℝ) by positivity)).mp hδ
      linarith

theorem risk_cell {d : ℕ} {X Y v w : O → ℝ} {p q p' q' δ V W u : ℝ}
    (hd : 0 < d) (hδ : 1 / (32 * (d : ℝ)) ≤ δ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p') (hq' : 0 ≤ q') (hu : 0 ≤ u)
    (hv : ∀ t, 0 ≤ v t) (hw : ∀ t, 0 ≤ w t) (hv1 : ∑ t, v t = 1) (hw1 : ∑ t, w t = 1)
    (hx : ∀ t, X t ≤ 2 * δ * (p * v t + p' * w t))
    (hy : ∀ t, Y t ≤ 2 * δ * (q' * v t + q * w t))
    (hmain : (∑ t, min (p * v t) ((u * q) * w t)) ≤ 2 * (2 / δ)^2 * V)
    (h₀ : min p (u * q') ≤ 8192 * (d : ℝ) * W)
    (h₁ : min p' (u * q) ≤ 8192 * (d : ℝ) * W)
    (h₂ : min p' (u * q') ≤ 8192 * (d : ℝ) * W) :
    readoutRisk X Y u ≤ 512 * (d : ℝ) * V + (49152 * (d : ℝ) * W) * δ := by
  have ht : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hnn : 0 ≤ ∑ t, min (p * v t) ((u * q) * w t) :=
    Finset.sum_nonneg fun t _ =>
      le_min (mul_nonneg hp (hv t)) (mul_nonneg (mul_nonneg hu hq) (hw t))
  have hm := risk_main hd hδ hnn hmain
  have hs := add_le_add (add_le_add ((risk_weights hv1 hv1 p (u * q')).trans h₀)
    (le_refl (∑ t, min (p * v t) ((u * q) * w t))))
    (add_le_add ((risk_weights hw1 hv1 p' (u * q')).trans h₂)
      ((risk_weights hw1 hw1 p' (u * q)).trans h₁))
  calc
    _ ≤ ∑ t, 2 * δ * ((min (p * v t) ((u * q') * v t) + min (p * v t) ((u * q) * w t)) +
        (min (p' * w t) ((u * q') * v t) + min (p' * w t) ((u * q) * w t))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h := min_le_min (hx t) (mul_le_mul_of_nonneg_left (hy t) hu)
      rw [mul_left_comm u (2 * δ), mul_add u, ← mul_assoc u, ← mul_assoc u,
        ← mul_min_of_nonneg _ _ (show 0 ≤ 2 * δ by positivity)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (risk_four (mul_nonneg hp (hv t))
        (mul_nonneg hp' (hw t)) (mul_nonneg (mul_nonneg hu hq') (hv t))
        (mul_nonneg (mul_nonneg hu hq) (hw t))) (by positivity))
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * δ by positivity)
      linarith only [h, hm]

end QuantumCommon
