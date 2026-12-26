import QuantumCommon.DriftContact

noncomputable section
namespace QuantumCommon
open Real

/-- Only the lower side of the contact surface is prescribed. -/
def driftExtension (p q c s V r R : ℝ) (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ d z t f, 0 ≤ d → d + |z-r| < R →
    d/4 ≤ V-t → V-t ≤ 4*d → d/4 ≤ V-f → V-f ≤ 4*d →
    0 ≤ G t f z ∧ stripCost p q c s z t f = G t f z * √(G t f z)

theorem drift_transform_bounds {X Y l u : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h₁ : l*(√Y)^3 ≤ X*√X) (h₂ : X*√X ≤ u*(√Y)^3) :
    min 1 l * Y ≤ X ∧ X ≤ max 1 u * Y := by
  rw [pow_succ,Real.sq_sqrt hY] at h₁ h₂
  rcases lt_trichotomy X Y with hl|he|hg
  · refine ⟨?_,hl.le.trans (le_mul_of_one_le_left hY (le_max_left _ _))⟩
    have hY' := hX.trans_lt hl
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hY).trans ?_
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hY')
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl.le) hX)
  · rw [he]
    exact ⟨mul_le_of_le_one_left hY (min_le_left _ _),
      le_mul_of_one_le_left hY (le_max_left _ _)⟩
  · refine ⟨(mul_le_of_le_one_left hY (min_le_left _ _)).trans hg.le,?_⟩
    have hX' := hY.trans_lt hg
    have hy' : 0 < Y := by
      rcases hY.eq_or_lt with hy'|hy'
      · rw [← hy',zero_mul,mul_zero] at h₂
        exact ((mul_pos hX' (sqrt_pos.mpr hX')).not_ge h₂).elim
      · exact hy'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hy')
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg.le) hX).trans h₂

end QuantumCommon
