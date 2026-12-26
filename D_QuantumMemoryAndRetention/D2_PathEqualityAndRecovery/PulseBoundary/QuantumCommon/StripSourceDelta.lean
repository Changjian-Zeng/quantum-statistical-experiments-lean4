import QuantumCommon.StripSourceResponse

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s z t f T F w A B η : ℝ}

private theorem strip_delta_axis (hp : 0 < spinSlope p) (hz : z < 1/2) (ht : t ≤ T) :
    arcCut p z t ≤ arcCut p z T ∧
    (1-2*z)*(arcCut p z T - arcCut p z t) = (spinSlope p)⁻¹*(T-t) := by
  have h : 0 < 1-2*z := by linarith
  unfold arcCut
  refine ⟨div_le_div_of_nonneg_right (sub_le_sub_right ht _) (mul_pos h hp).le,?_⟩
  field_simp
  ring

theorem strip_delta_cut (hp : 0 < spinSlope p) (hq : 0 < spinSlope q)
    (hz : z < 1/2) (ht : t ≤ T) (hf : f ≤ F) :
    let L := min (spinSlope p)⁻¹ (spinSlope q)⁻¹
    let U := max (spinSlope p)⁻¹ (spinSlope q)⁻¹
    let d := (1-2*z)*((arcCut p z T - arcCut p z t) + (arcCut q z F - arcCut q z f))
    arcCut p z t ≤ arcCut p z T ∧ arcCut q z f ≤ arcCut q z F ∧
    L*((T-t)+(F-f)) ≤ d ∧ d ≤ U*((T-t)+(F-f)) := by
  obtain ⟨h₁,h₂⟩ := strip_delta_axis hp hz ht
  obtain ⟨h₃,h₄⟩ := strip_delta_axis hq hz hf
  dsimp only
  rw [mul_add (1-2*z),h₂,h₄,mul_add (min _ _),mul_add (max _ _)]
  exact ⟨h₁,h₃,add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr ht))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hf)),
    add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr ht))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hf))⟩

theorem strip_delta_transfer {L U d D e x y l u : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hB : 0 < B) (hl : 0 < l) (hu : 0 < u)
    (hd : 0 ≤ d)
    (hx : A/w ≤ x) (hy : y ≤ B/w)
    (hd₁ : L*D ≤ d) (hd₂ : d ≤ U*D)
    (he : l*x*d ≤ e) (he' : e ≤ u*y*d) :
    (l*A*L)/w*D ≤ e ∧ e ≤ (u*B*U)/w*D := by
  constructor
  · calc
      _ = l*(A/w)*(L*D) := by ring
      _ ≤ l*(A/w)*d := mul_le_mul_of_nonneg_left hd₁ (by positivity)
      _ ≤ l*x*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hl.le) hd
      _ ≤ e := he
  · calc
      e ≤ u*y*d := he'
      _ ≤ u*(B/w)*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hu.le) hd
      _ ≤ u*(B/w)*(U*D) := mul_le_mul_of_nonneg_left hd₂ (by positivity)
      _ = (u*B*U)/w*D := by ring

end QuantumCommon
