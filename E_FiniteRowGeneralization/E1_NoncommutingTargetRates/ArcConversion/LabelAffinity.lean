import TableRepeat
import QuantumCommon.SignedTest
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real Filter
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {A B Z : Sq I}

def root_agreement (A B : Sq I) := (CFC.sqrt A * CFC.sqrt B).trace.re

theorem root_trace (A B : Sq I) :
    0 ≤ root_agreement A B ∧ (CFC.sqrt A * CFC.sqrt B).trace = (root_agreement A B : ℂ) := by
  have p := (positive_trace_product (CFC.sqrt_nonneg A).posSemidef
    (CFC.sqrt_nonneg B).posSemidef).1
  exact ⟨(Complex.nonneg_iff.mp p).1,Complex.ext rfl (Complex.nonneg_iff.mp p).2.symm⟩

theorem root_identical (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : 1 ≤ root_agreement A B) : A = B := by
  let U := CFC.sqrt A - CFC.sqrt B
  have p := (Matrix.posSemidef_conjTranspose_mul_self U).trace_nonneg
  have z : (Uᴴ * U).trace = 0 := by
    refine le_antisymm ?_ p
    unfold U
    rw [conjTranspose_sub,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
      (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub,CFC.sqrt_mul_sqrt_self _ ha.1.nonneg,
      CFC.sqrt_mul_sqrt_self _ hb.1.nonneg,trace_sub,trace_sub,trace_sub,ha.2,hb.2,
      trace_mul_comm (CFC.sqrt B) (CFC.sqrt A),(root_trace A B).2,Complex.le_def]
    simp
    linarith
  have e := sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp z :
    CFC.sqrt A - CFC.sqrt B = 0)
  exact (CFC.sqrt_mul_sqrt_self _ ha.1.nonneg).symm.trans
    ((congrArg (fun M => M*M) e).trans (CFC.sqrt_mul_sqrt_self _ hb.1.nonneg))

theorem root_tensor (ha : A.PosSemidef) (n : ℕ) :
    CFC.sqrt (tensorPowerMat A n) = tensorPowerMat (CFC.sqrt A) n := by
  have e := CFC.sqrt_sq _ (tensorPowerMat_posSemidef (CFC.sqrt_nonneg A).posSemidef n).nonneg
  rwa [sq,tensorPowerMat_mul,CFC.sqrt_mul_sqrt_self A ha.nonneg] at e

theorem root_power (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    root_agreement (tensorPowerMat A n) (tensorPowerMat B n) = (root_agreement A B)^n := by
  apply Complex.ofReal_injective
  rw [← (root_trace _ _).2,root_tensor ha,root_tensor hb,tensorPowerMat_mul,
    tensorPowerMat_trace,(root_trace A B).2,Complex.ofReal_pow]

theorem root_common (hz : Z.PosSemidef) (a : Z ≤ A) (b : Z ≤ B) :
    Z.trace.re ≤ root_agreement A B := by
  have p := (Complex.nonneg_iff.mp (positive_trace_product
    (Matrix.le_iff.mp (CFC.monotone_sqrt a)) (CFC.sqrt_nonneg Z).posSemidef).1).1
  have q := (Complex.nonneg_iff.mp (positive_trace_product
    (CFC.sqrt_nonneg A).posSemidef (Matrix.le_iff.mp (CFC.monotone_sqrt b))).1).1
  rw [Matrix.sub_mul,CFC.sqrt_mul_sqrt_self Z hz.nonneg,trace_sub,Complex.sub_re] at p
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at q
  exact (sub_nonneg.mp p).trans (sub_nonneg.mp q)

end PacketSystems
