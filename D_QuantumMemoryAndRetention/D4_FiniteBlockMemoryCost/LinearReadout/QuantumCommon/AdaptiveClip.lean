import QuantumCommon.Core

/-! Clipping a nonnegative pair while preserving its product. -/
namespace QuantumCommon

private theorem clip_interval {a b A B C D R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a * b = R)
    (hA : 0 < A) (hC : 0 < C) (hab : A ≤ B) (hcd : C ≤ D)
    (had : A * D = R) (hbc : B * C = R) :
    ∃ s t : ℝ, A ≤ s ∧ s ≤ B ∧ C ≤ t ∧ t ≤ D ∧
      s * t = R ∧ s ≤ a + A ∧ t ≤ b + C := by
  rcases le_total a A with h|h
  · have ht : D ≤ b := by
      apply le_of_mul_le_mul_left _ hA
      rw [had, ← he]
      exact mul_le_mul_of_nonneg_right h hb
    exact ⟨A, D, le_rfl, hab, hcd, le_rfl, had, le_add_of_nonneg_left ha,
      ht.trans (le_add_of_nonneg_right hC.le)⟩
  rcases le_total b C with g|g
  · have hs : B ≤ a := by
      apply le_of_mul_le_mul_right _ hC
      rw [hbc, ← he]
      exact mul_le_mul_of_nonneg_left g ha
    exact ⟨B, C, hab, le_rfl, le_rfl, hcd, hbc,
      hs.trans (le_add_of_nonneg_right hA.le), le_add_of_nonneg_left hb⟩
  have hs : a ≤ B := by
    apply le_of_mul_le_mul_right _ hC
    rw [hbc, ← he]
    exact mul_le_mul_of_nonneg_left g ha
  have ht : b ≤ D := by
    apply le_of_mul_le_mul_left _ hA
    rw [had, ← he]
    exact mul_le_mul_of_nonneg_right h hb
  exact ⟨a, b, h, hs, g, ht, he, le_add_of_nonneg_right hA.le, le_add_of_nonneg_right hC.le⟩

theorem adaptive_clip {a b h r l m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a * b = r ^ 2) (hh : 0 < h) (hr : 0 ≤ r) (hl : 0 < l) (hm : 0 < m)
    (hw : h ^ 2 ≤ l * m) :
    ∃ s t : ℝ, h * r / m ≤ s ∧ s ≤ l * r / h ∧ h * r / l ≤ t ∧ t ≤ m * r / h ∧
      s * t = r ^ 2 ∧ s ≤ a + h * r / m ∧ t ≤ b + h * r / l := by
  rcases hr.eq_or_lt with hz|hr'
  · subst r
    exact ⟨0, 0, by simp [ha, hb]⟩
  refine clip_interval ha hb he (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rw [div_le_div_iff₀ hm hh]
    nlinarith only [mul_le_mul_of_nonneg_right hw hr]
  · rw [div_le_div_iff₀ hl hh]
    nlinarith only [mul_le_mul_of_nonneg_right hw hr]
  · field_simp
  · field_simp

end QuantumCommon
