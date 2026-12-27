import OuterComparison.OuterOrder

/-! The interior of a tensor power is a scalar multiple of the reference
power, including the empty word. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory

theorem outer_power_interior {J : Type} [Fintype J] [DecidableEq J] {R Y Q : Sq J}
    (hr : IsQuantumState R) (hy : IsQuantumState Y) (hq : OuterProjection R Q)
    (hi : Y = (1 - (Q * Y * Q).trace.re) • R + Q * Y * Q) (n : ℕ) :
    let D := 1 - tensorPowerMat (1 - Q) n
    tensorPowerMat Y n = (1 - (D * tensorPowerMat Y n * D).trace.re) • tensorPowerMat R n +
      D * tensorPowerMat Y n * D := by
  let a := 1 - (Q * Y * Q).trace.re
  have l : (1 - Q) * Y = a • R := by
    have z : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hq.2.1,sub_self]
    have f : (1 - Q) * R = R := by
      rw [Matrix.sub_mul,Matrix.one_mul,outer_cut_perp hr.1 hq.1 hq.2.2.1,sub_zero]
    change Y = a • R + Q * Y * Q at hi
    rw [hi,Matrix.mul_add,Matrix.mul_smul,f,← Matrix.mul_assoc,← Matrix.mul_assoc,
      z,Matrix.zero_mul,Matrix.zero_mul,add_zero]
  have c : Y * (1 - Q) = (1 - Q) * Y := by
    have e := congrArg Matrix.conjTranspose l
    rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hq.1.eq,hy.1.1.eq,
      conjTranspose_smul,star_trivial,hr.1.1.eq] at e
    exact e.trans l.symm
  let E := tensorPowerMat (1 - Q) n
  let W := tensorPowerMat Y n
  have f : E * E = E := by
    unfold E
    rw [tensorPowerMat_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.one_mul,hq.2.1,sub_self,sub_zero]
  have g : W * E = E * W := by
    unfold W E
    rw [tensorPowerMat_mul,tensorPowerMat_mul,c]
  have h : E * W = a^n • tensorPowerMat R n := by
    unfold W E
    rw [tensorPowerMat_mul,l]
    ext x y : 1
    simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]
  have u : (1 - E) * W * (1 - E) = W - a^n • tensorPowerMat R n := by
    have z : (1 - E) * E = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,f,sub_self]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,g,← Matrix.mul_assoc,z,
      Matrix.zero_mul,sub_zero,Matrix.sub_mul,Matrix.one_mul,h]
  dsimp only
  rw [u]
  unfold W
  rw [trace_sub,trace_smul,tensorPowerMat_trace,tensorPowerMat_trace,
    hr.2,hy.2,one_pow,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.one_re,
    mul_one,sub_sub_cancel,add_sub_cancel]

end QuantumCommon
