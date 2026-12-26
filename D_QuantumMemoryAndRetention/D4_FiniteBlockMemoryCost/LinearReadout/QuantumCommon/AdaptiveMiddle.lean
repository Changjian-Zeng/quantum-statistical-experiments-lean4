import QuantumCommon.Core

/-! A monotone truncation with quadratic estimates from either endpoint. -/
noncomputable section
namespace QuantumCommon

def adaptiveMiddle (h s : ℝ) : ℝ := 2 * min (max (s - h/4) 0) (h/2)

variable {h s t : ℝ}

theorem adaptive_middle_zero (hh : 0 ≤ h) : adaptiveMiddle h 0 = 0 := by
  unfold adaptiveMiddle
  rw [max_eq_right (by linarith : 0 - h/4 ≤ 0), min_eq_left (by linarith : 0 ≤ h/2),
    mul_zero]

theorem adaptive_middle_full (hh : 0 ≤ h) : adaptiveMiddle h h = h := by
  unfold adaptiveMiddle
  rw [min_eq_right (le_trans (by linarith : h/2 ≤ h - h/4) (le_max_left _ _))]
  linarith

theorem adaptive_middle_step (_hh : 0 ≤ h) (hst : s ≤ t) :
    0 ≤ adaptiveMiddle h t - adaptiveMiddle h s ∧
      adaptiveMiddle h t - adaptiveMiddle h s ≤ 2 * (t - s) := by
  unfold adaptiveMiddle
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (min_le_min (max_le_max (by linarith : s - h/4 ≤ t - h/4) le_rfl) le_rfl) (by linarith))
  · have hmax : max (t - h/4) 0 ≤ max (s - h/4) 0 + (t-s) := by
      refine max_le ?_ ?_
      · linarith [le_max_left (s-h/4) 0]
      · linarith [le_max_right (s-h/4) 0]
    rcases le_total (max (s - h/4) 0) (h/2) with hl|hl
    · rw [min_eq_left hl]
      linarith [min_le_left (max (t-h/4) 0) (h/2)]
    · rw [min_eq_right hl]
      linarith [min_le_right (max (t-h/4) 0) (h/2)]

theorem adaptive_middle_reflect (hh : 0 ≤ h) :
    h - adaptiveMiddle h s = adaptiveMiddle h (h-s) := by
  unfold adaptiveMiddle
  rcases le_total s (h/4) with hl|hl
  · rw [max_eq_right (by linarith : s - h/4 ≤ 0), min_eq_left (by linarith : 0 ≤ h/2),
      min_eq_right (le_trans (by linarith : h/2 ≤ h-s-h/4) (le_max_left _ _))]
    linarith
  rcases le_total s (3*h/4) with hu|hu
  · rw [max_eq_left (by linarith : 0 ≤ s-h/4), min_eq_left (by linarith : s-h/4 ≤ h/2),
      max_eq_left (by linarith : 0 ≤ h-s-h/4), min_eq_left (by linarith : h-s-h/4 ≤ h/2)]
    linarith
  · rw [min_eq_right (le_trans (by linarith : h/2 ≤ s-h/4) (le_max_left _ _)),
      max_eq_right (by linarith : h-s-h/4 ≤ 0), min_eq_left (by linarith : 0 ≤ h/2)]
    linarith

theorem adaptive_middle_left (hh : 0 ≤ h) : h * adaptiveMiddle h s ≤ 2 * s^2 := by
  have hu := mul_le_mul_of_nonneg_left
    (min_le_left (max (s-h/4) 0) (h/2)) hh
  unfold adaptiveMiddle
  rcases le_total (s-h/4) 0 with hl|hl
  · rw [max_eq_right hl] at hu ⊢
    linarith [sq_nonneg s]
  · rw [max_eq_left hl] at hu ⊢
    linarith [sq_nonneg (s-h/2)]

theorem adaptive_middle_right (hh : 0 ≤ h) :
    h * (h - adaptiveMiddle h s) ≤ 2 * (h-s)^2 := by
  rw [adaptive_middle_reflect hh]
  exact adaptive_middle_left hh

theorem adaptive_middle (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ h) :
    adaptiveMiddle h 0 = 0 ∧ adaptiveMiddle h h = h ∧
    0 ≤ adaptiveMiddle h t - adaptiveMiddle h s ∧
    adaptiveMiddle h t - adaptiveMiddle h s ≤ 2 * (t-s) ∧
    h * adaptiveMiddle h s ≤ 2 * s^2 ∧
    h * (h - adaptiveMiddle h s) ≤ 2 * (h-s)^2 := by
  have hh := (hs.trans hst).trans ht
  have hd := adaptive_middle_step hh hst
  exact ⟨adaptive_middle_zero hh, adaptive_middle_full hh, hd.1, hd.2,
    adaptive_middle_left hh, adaptive_middle_right hh⟩

end QuantumCommon
