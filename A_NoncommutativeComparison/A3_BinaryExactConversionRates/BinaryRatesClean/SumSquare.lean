import ArcResult

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

theorem sum_square {X : Sq I} (p : X.PosSemidef) (R : J → Sq I) (h : ∑ e, R e = 1) :
    X ≤ (Fintype.card J : ℝ) • ∑ e, (R e)ᴴ * X * R e := by
  have t : (∑ e, (R e)ᴴ) = 1 := by rw [← conjTranspose_sum,h,conjTranspose_one]
  have k (e f : J) : (R e)ᴴ * X * R f + (R f)ᴴ * X * R e ≤
      (R e)ᴴ * X * R e + (R f)ᴴ * X * R f := by
    apply Matrix.le_iff.mpr
    convert p.conjTranspose_mul_mul_same (R e - R f) using 1
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have a := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun f _ => k e f))
  simp only [Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, t,h,
    Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ, ← Finset.smul_sum] at a
  rw [Nat.cast_smul_eq_nsmul]
  rw [← two_smul ℝ,← two_smul ℝ] at a
  exact (smul_le_smul_iff_of_pos_left (two_pos : (0 : ℝ) < 2)).mp a

end ArcOrder
#print axioms ArcOrder.sum_square
