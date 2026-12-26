import WeakSection
import WeakLocal

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert CongruentForms Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
variable {G : Type} [Fintype G] [DecidableEq G] {A ρ Q Y : Sq G}

def axisRoot (Q A : Sq G) : Sq G := (CFC.sqrt (fill Q A))⁻¹ - (1-Q)

structure AxisInverse (Q A Y : Sq G) : Prop where
  herm : Y.IsHermitian
  right : Y*Q = Y
  left : Q*Y = Y
  mid : Y*A*Y = Q
  twice : Y*Y*A*Q = Q

theorem axis_inverse (hq : Q.IsHermitian) (qq : Q*Q = Q) (h : (fill Q A).PosDef) :
    AxisInverse Q A (axisRoot Q A) := by
  let R := 1-Q
  let V := CFC.sqrt (fill Q A)
  let Y := axisRoot Q A
  have q : Q*R = 0 := by rw [show R = 1-Q from rfl,Matrix.mul_sub,Matrix.mul_one,qq,sub_self]
  have r : R*R = R := by
    change (1-Q)*R = R
    rw [Matrix.sub_mul,Matrix.one_mul,q,sub_zero]
  have p : V.PosDef := form_sqrt_pos h
  have z : V*V = fill Q A := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  have v : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp p.isUnit)
  have vr : V * R = R := by
    apply (p.add_posSemidef Matrix.PosSemidef.one).isUnit.mul_left_cancel
    rw [Matrix.add_mul,Matrix.add_mul,← Matrix.mul_assoc,z,fill,Matrix.add_mul,
      Matrix.mul_assoc _ Q R,q,Matrix.mul_zero,zero_add,Matrix.one_mul,Matrix.one_mul]
    change R * R + V * R = V * R + R
    rw [r,add_comm]
  have ir : V⁻¹ * R = R := by
    conv_lhs => rhs; rw [← vr]
    rw [← Matrix.mul_assoc,v,Matrix.one_mul]
  have yh : Y.IsHermitian :=
    p.inv.isHermitian.sub (Matrix.isHermitian_one.sub hq)
  have yr : Y*R = 0 := by
    change (V⁻¹-R)*R = 0
    rw [Matrix.sub_mul,ir,r,sub_self]
  have yq : Y * Q = Y := by
    rw [show R = 1-Q from rfl,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at yr
    exact yr.symm
  have qy : Q * Y = Y := by
    simpa only [conjTranspose_mul,hq.eq,yh.eq] using congrArg Matrix.conjTranspose yq
  have yv : Y*V = Q := by
    have rv : R*V = R := by
      have hr : R.IsHermitian := Matrix.isHermitian_one.sub hq
      simpa only [conjTranspose_mul,hr.eq,p.1.eq] using congrArg Matrix.conjTranspose vr
    change (V⁻¹-R)*V = Q
    rw [Matrix.sub_mul,v,rv,show R = 1-Q from rfl,sub_sub_cancel]
  have vy : V*Y = Q := by
    simpa only [conjTranspose_mul,hq.eq,yh.eq,p.1.eq] using congrArg Matrix.conjTranspose yv
  refine ⟨yh,yq,qy,?_,?_⟩
  · have t : Y * fill Q A * Y = Q := by
      rw [← z,← Matrix.mul_assoc,yv,Matrix.mul_assoc,vy,qq]
    change Y*(Q*A*Q+R)*Y = Q at t
    rwa [Matrix.mul_add,yr,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,yq,
      Matrix.mul_assoc _ Q Y,qy] at t
  · have t : Y * Y * fill Q A = Q := by
      rw [← z,← Matrix.mul_assoc,Matrix.mul_assoc Y Y V,yv,yq,yv]
    change Y * Y * (Q*A*Q+R) = Q at t
    rwa [Matrix.mul_add,Matrix.mul_assoc _ Y R,yr,Matrix.mul_zero,add_zero,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Y Y Q,yq] at t

end ArcRates
#print axioms ArcRates.axisRoot
#print axioms ArcRates.AxisInverse
#print axioms ArcRates.AxisInverse.herm
#print axioms ArcRates.AxisInverse.right
#print axioms ArcRates.AxisInverse.left
#print axioms ArcRates.AxisInverse.mid
#print axioms ArcRates.AxisInverse.twice
#print axioms ArcRates.axis_inverse
