import QuantumCommon.OrderDomain

/-! Cross multiplication removes both unknown matrix factors. The
zero-mass case is handled before choosing a positive reference row. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I J τ : Type} [Fintype I] [Fintype J]
    {C : τ → Sq I} {B : τ → Sq J} {Q : Sq J}

theorem outer_shape_test (hc : ∀ i, (C i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (hq : ∀ i, Q * B i * Q = B i) :
    (∃ D : Sq J, D.PosSemidef ∧ Q * D * Q = D ∧ D.trace.re ≤ 1 ∧
      ∀ i, B i = (C i).trace.re • D) ↔
    (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
      ∀ i j, (C j).trace.re • B i = (C i).trace.re • B j := by
  have hp (i) := (Complex.nonneg_iff.mp (hc i).trace_nonneg).1
  constructor
  · rintro ⟨D,_,_,ht,e⟩
    constructor
    · intro i
      rw [e, trace_smul, Complex.smul_re, smul_eq_mul]
      exact mul_le_of_le_one_right (hp i) ht
    · intro i j
      rw [e i, e j, smul_comm]
  · rintro ⟨ht,cross⟩
    by_cases h : ∃ j, 0 < (C j).trace.re
    · obtain ⟨j,hj⟩ := h
      refine ⟨(C j).trace.re⁻¹ • B j, (hb j).smul (inv_pos.mpr hj).le, ?_, ?_, ?_⟩
      · rw [Matrix.mul_smul, Matrix.smul_mul, hq]
      · rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ hj, mul_one]
        exact ht j
      · intro i
        rw [smul_comm, ← cross i j, inv_smul_smul₀ hj.ne']
    · push Not at h
      refine ⟨0, PosSemidef.zero, by simp, by simp, fun i => ?_⟩
      rw [smul_zero]
      apply (hb i).trace_eq_zero_iff.mp
      have u := Complex.nonneg_iff.mp (hb i).trace_nonneg
      exact Complex.ext (le_antisymm ((ht i).trans (h i)) u.1) u.2.symm

theorem outer_source_test (hc : ∀ i, (C i).PosSemidef) :
    (∃ A : Sq I, ∀ i, C i = (C i).trace.re • A) ↔
      ∀ i j, (C j).trace.re • C i = (C i).trace.re • C j := by
  classical
  constructor
  · rintro ⟨A,h⟩ i j
    calc
      _ = (C j).trace.re • ((C i).trace.re • A) := congrArg _ (h i)
      _ = (C i).trace.re • ((C j).trace.re • A) := smul_comm _ _ _
      _ = (C i).trace.re • C j := congrArg _ (h j).symm
  · intro h
    obtain ⟨A,_,_,_,e⟩ := (outer_shape_test (Q := 1) hc hc (by simp)).mpr
      ⟨fun _ => le_rfl,h⟩
    exact ⟨A,e⟩

end QuantumCommon
