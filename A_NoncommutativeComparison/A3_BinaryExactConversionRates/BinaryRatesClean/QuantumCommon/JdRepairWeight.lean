import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {O : Type} [Fintype O]

/-- A contracting phase correction also handles a zero target overlap. -/
theorem jdRepair_phase {c a : ℂ} (h : ‖c‖ ≤ ‖a‖) :
    ∃ z : ℂ, z*a = c ∧ z*star z ≤ 1 := by
  by_cases ha : a = 0
  · have hc : c = 0 := norm_le_zero_iff.mp (by simpa [ha] using h)
    exact ⟨0,by simp [hc],by simp⟩
  have hz : ‖c/a‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr h
  refine ⟨c/a,div_mul_cancel₀ c ha,?_⟩
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact_mod_cast pow_le_one₀ (norm_nonneg _) hz

theorem jdRepair_shrink (u v : O → ℂ) {c : ℂ} (h : ‖c‖ ≤ ‖star u ⬝ᵥ v‖) :
    ∃ w : O → ℂ, star u ⬝ᵥ w = c ∧ star w ⬝ᵥ w ≤ star v ⬝ᵥ v ∧
      ∀ p : ℂ, 0 ≤ p → p • vecProj w ≤ p • vecProj v := by
  obtain ⟨z,hz,hu⟩ := jdRepair_phase h
  have hv : 0 ≤ star v ⬝ᵥ v := by
    rw [dotProduct_comm,← trace_vecMulVec]
    exact (vecProj_posSemidef v).trace_nonneg
  refine ⟨z • v,by rw [dotProduct_smul,smul_eq_mul,hz],?_,?_⟩
  · rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc, mul_comm (star z)]
    exact mul_le_of_le_one_left hv hu
  · intro p hp
    have he : vecProj (z • v) = (z*star z) • vecProj v := by
      ext i j : 1
      simp [vecProj_apply]
      ring
    rw [he,smul_smul]
    apply sub_nonneg.mp
    rw [← sub_smul]
    exact ((vecProj_posSemidef v).smul (sub_nonneg.mpr
      (mul_le_of_le_one_right hp hu))).nonneg

end QuantumCommon
