import QuantumCommon.OrbitSplit

/-! The optimal choice of the scalar in the quadratic error bound. -/
namespace QuantumCommon

theorem orbit_scalar {A B C : ℝ} (hA : 15/16 ≤ A) (hB : B ≤ 1/16)
    (h : ∀ u : ℝ, 0 < u → u < 1 → (1-u)*A ≤ C + (1/u-1)*B) :
    (Real.sqrt (15/16) - 1/4)^2 ≤ C ∧ 1/2 < C := by
  let z := Real.sqrt (15/16)
  have hz : 0 < z := by unfold z; positivity
  have h2 : z^2 = 15/16 := Real.sq_sqrt (by norm_num)
  have hz1 : 1 < 4*z := by nlinarith
  have hz2 : z < 1 := by nlinarith
  have hu : 0 < 1/(4*z) := by positivity
  have hv : 1/(4*z) < 1 := (div_lt_one (by positivity)).mpr hz1
  have hh := h _ hu hv
  rw [one_div_one_div] at hh
  have hl : (z - 1/4)^2 ≤ C := by
    have hleft : (1 - 1/(4*z)) * z^2 ≤ (1 - 1/(4*z)) * A :=
      mul_le_mul_of_nonneg_left (h2.le.trans hA) (sub_nonneg.mpr hv.le)
    have hright := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hz1.le)
    have he : (z-1/4)^2 = (1-1/(4*z))*z^2 - (4*z-1)*(1/16) := by
      field_simp
      ring
    linarith only [he, hleft, hh, hright]
  exact ⟨hl, lt_of_lt_of_le (by nlinarith) hl⟩

end QuantumCommon
