import OuterComparison.OuterAllocation

/-! In a single class with one target, normalizing the compressed row
at the larger mass attains the required bound. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

theorem outer_residual_slack {J : Type} [Fintype J] [DecidableEq J] {R Y Q : Sq J}
    (hr : IsQuantumState R) (hy : IsQuantumState Y) (hq : OuterProjection R Q)
    (hi : Y = (1 - (Q * Y * Q).trace.re) • R + Q * Y * Q) {p : ℝ} (hp : 0 ≤ p) :
    ∃ D ∈ outerDomain Q, ∃ U : Sq J, U.PosSemidef ∧ (U - (outerMix R p D - Y)).PosSemidef ∧
      U.trace.re ≤ max ((Q * Y * Q).trace.re - p) 0 := by
  let B := Q * Y * Q
  let b := B.trace.re
  have hb : B.PosSemidef := (outer_mass_bounds hy hq.1 hq.2.1).1
  have fix : Q * B * Q = B := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq.2.1,Matrix.mul_assoc,hq.2.1]
  change Y = (1 - b) • R + B at hi
  have scale (t : ℝ) (ht : 0 ≤ t) (h : b ≤ t) :
      ∃ D ∈ outerDomain Q, t • D = B ∧ (b = t → 0 < t → D.trace.re = 1) := by
    rcases ht.eq_or_lt with h0 | ht
    · have u := Complex.nonneg_iff.mp hb.trace_nonneg
      have z := hb.trace_eq_zero_iff.mp (Complex.ext
        (le_antisymm (h.trans h0.ge) u.1) u.2.symm)
      exact ⟨0,⟨PosSemidef.zero, by simp, by simp⟩, by rw [smul_zero,z],
        fun _ ht => (ht.ne h0).elim⟩
    · have tr : (t⁻¹ • B).trace.re = t⁻¹ * b := by
        rw [trace_smul,Complex.smul_re,smul_eq_mul]
      exact ⟨t⁻¹ • B,⟨hb.smul (inv_pos.mpr ht).le,
        by rw [tr,inv_mul_le_iff₀ ht,mul_one]; exact h,
        by rw [Matrix.mul_smul,Matrix.smul_mul,fix]⟩,
        smul_inv_smul₀ ht.ne' _, fun e _ => by rw [tr,e,inv_mul_cancel₀ ht.ne']⟩
  rcases le_or_gt b p with h|h
  · obtain ⟨D,hd,e,_⟩ := scale p hp h
    have k : outerMix R p D = Y := by rw [outer_mix_formula,e]; exact hi.symm
    exact ⟨D,hd,0,PosSemidef.zero,by rw [k,sub_self,sub_self]; exact PosSemidef.zero,
      by rw [trace_zero,Complex.zero_re]; exact le_max_right _ _⟩
  · obtain ⟨D,hd,e,t⟩ := scale b (hp.trans h.le) le_rfl
    have pos := sub_nonneg.mpr h.le
    refine ⟨D,hd,(b-p) • R,hr.1.smul pos,?_,?_⟩
    · have k : (b-p) • R - (outerMix R p D - Y) = (b-p) • D := by
        rw [outerMix,t rfl (hp.trans_lt h),mul_one,hi]
        calc
          _ = B - p • D := by module
          _ = _ := by rw [sub_smul,e]
      rw [k]
      exact hd.1.smul pos
    · rw [trace_smul,Complex.smul_re,smul_eq_mul,hr.2,Complex.one_re,mul_one]
      exact le_max_left _ _

end QuantumCommon
