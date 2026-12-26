import BranchFull
import FormBase
import PinnedRingAlgebra

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

variable {K W X Y : Sq D} {s a : ℝ}

theorem residual (hk : Kᴴ * K ≤ 1) (ha : 0 < a) (hl : a < 1) :
    ∃ W : Sq D, W.PosDef ∧
      (exp (log a / 2) • K)ᴴ * (exp (log a / 2) • K) + Wᴴ * W = 1 := by
  have hp : (1 - a • (Kᴴ * K)).PosDef := by
    have h := (Matrix.PosDef.one.smul (sub_pos.mpr hl)).add_posSemidef
      ((Matrix.le_iff.mp hk).smul ha.le)
    rw [sub_smul,one_smul,smul_sub] at h
    convert h using 1
    abel
  refine ⟨_,form_sqrt_pos hp,?_⟩
  rw [form_root_gram hp,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← exp_add,add_halves,exp_log ha,add_sub_cancel]

theorem surround {A B : Sq D} (ha : A.PosDef) (hb : B.PosDef) :
    (A * B * A).PosDef := by
  have h := hb.posSemidef.conjTranspose_mul_mul_same A
  rw [ha.isHermitian.eq] at h
  exact h.posDef_iff_isUnit.mpr ((ha.isUnit.mul hb.isUnit).mul ha.isUnit)

theorem residual_negative (h : Kᴴ*K + Wᴴ*W = 1) (hw : W.PosDef)
    (hx : X.PosDef) (hn : s < 0) (Y : Sq D) :
    ∃ Z : Sq D, Z.PosDef ∧
      Full (contractChannel K W h) X (fromBlocks Y 0 0 Z) s 0 := by
  have px : (Xᴴ * X).PosDef := by
    have t := (Matrix.posSemidef_conjTranspose_mul_self X).posDef_iff_isUnit
    exact t.mpr ((show IsUnit Xᴴ by rw [hx.isHermitian.eq]; exact hx.isUnit).mul hx.isUnit)
  have pu := surround hw.inv px
  let Z := CFC.sqrt (W⁻¹ * (Xᴴ * X) * W⁻¹)
  have e : (Z * W)ᴴ * (Z * W) = Xᴴ * X := by
    have i := (Matrix.isUnit_iff_isUnit_det _).mp hw.isUnit
    rw [conjTranspose_mul,hw.isHermitian.eq,Matrix.mul_assoc W,← Matrix.mul_assoc Zᴴ,
      show Zᴴ * Z = _ from form_root_gram pu,Matrix.mul_assoc _ W⁻¹ W,
      Matrix.nonsing_inv_mul _ i,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ i,
      Matrix.one_mul]
  refine ⟨Z,form_sqrt_pos pu,(branch_test_iff h (hn.trans zero_lt_one) _ _ _).mpr ?_⟩
  intro I fi di T ht
  refine ⟨fun p => (hn.not_ge p.le).elim,fun _ => ?_⟩
  rw [statistic_gram e (hn.trans zero_lt_one) ht]
  exact le_add_of_nonneg_left (statistic_nonneg ht s _)

theorem residual_positive
    (h : (exp (log a / 2) • K)ᴴ * (exp (log a / 2) • K) + Wᴴ * W = 1)
    (hx : X.PosDef) (ha : 0 < a) (hl : a < 1) (hs : 0 < s) (hu : s < 1)
    (g : (Y*K)ᴴ * (Y*K) ≤ Xᴴ * X) :
    ∃ Z : Sq D, Z.PosDef ∧ Full (contractChannel _ W h) X
      (fromBlocks (exp (-s * log a / 2) • Y) 0 0 Z) s 0 := by
  let u := (1-s)*(-log a)/s
  have hu' : 0 < u := div_pos (mul_pos (sub_pos.mpr hu) (neg_pos.mpr (log_neg ha hl))) hs
  obtain ⟨z,hz,b⟩ := remainder_scaled hx g hs hu hu' W
  refine ⟨z • (1:Sq D),Matrix.PosDef.one.smul hz,(branch_test_iff h hu _ _ _).mpr ?_⟩
  intro I fi di T ht
  refine ⟨fun _ => ?_,fun n => (hs.not_ge n.le).elim⟩
  have p : -s * log a / 2 + log a / 2 = -s * u / 2 := by
    unfold u
    field_simp
    ring
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← exp_add,p,← Matrix.smul_mul]
  exact b I T ht

end PinRev
#print axioms PinRev.residual
#print axioms PinRev.surround
#print axioms PinRev.residual_negative
#print axioms PinRev.residual_positive