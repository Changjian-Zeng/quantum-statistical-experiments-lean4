import NcResetAbsorb
import NcManySupport

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q I O R : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

variable [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] {γ : ℝ}

omit [Fintype U] [Fintype Q] [Fintype R] in
theorem reset_floor_shuffle :
    let e := floorPair m (U ⊕ Q) R
    ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q)).submatrix e e =
      tensorPowerMat (FloorH U Q) m ⊗ₖ (1 : Sq R) := by
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,tensorPowerMat_apply,prod_mul_distrib,
    Matrix.one_apply,floorPair,Equiv.coe_fn_mk,Prod.mk.injEq,ite_true,mul_one]
  have hh (a b : Fin m → U ⊕ Q) :
      (∏ j, if a j = b j then (1:ℂ) else 0) = if a = b then 1 else 0 := by
    by_cases h : a = b
    · subst b; simp
    rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [hh (fun i => (x.1 i).1) (fun i => (y.1 i).1)]
  split_ifs <;> simp_all

theorem reset_floor_slot (U Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] (hg' : γ ≤ 1) :
    (γ / Fintype.card U) • FloorH U Q ≤ choiOnPairs (FloorMap U Q γ) := by
  rw [floor_choi]
  exact le_add_of_nonneg_left ((vecProj_posSemidef _).smul (sub_nonneg.mpr hg')).nonneg

theorem reset_floor_lower (m : ℕ) (U Q R : Type)
    [Fintype U] [Fintype Q] [Fintype R] [DecidableEq U] [DecidableEq Q] [DecidableEq R]
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (γ / Fintype.card U)^m •
      ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q)) ≤
        choiOnPairs (ActionMap (FloorSuper m U Q R γ)) := by
  have he := floor_const_mono (floor_h_psd U Q) (div_nonneg hg (Nat.cast_nonneg _))
    (reset_floor_slot U Q hg') m R
  rw [← floor_power,← reset_floor_shuffle,floor_action_shuffle] at he
  exact floor_submatrix_mono he (floorPair m (U ⊕ Q) R).symm

theorem reset_half_lower (T : Sq (Space m (U ⊕ Q) R) →ₗ[ℂ] Sq (Space m (U ⊕ Q) Unit))
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ht : (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤ choiOnPairs T) :
    ((1/2:ℝ)*(γ / Fintype.card U)^m) •
      ((1 : Sq (Space m (U ⊕ Q) R)) ⊗ₖ ManySpace m Unit (FloorP U Q)) ≤
        choiOnPairs T := by
  rw [← smul_smul]
  exact (smul_le_smul_of_nonneg_left (reset_floor_lower m U Q R hg hg')
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ht

end NoncommutingTargetRates
