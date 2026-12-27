import NcFloorChoi

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] (U Q : Type)
  [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [DecidableEq D] in
theorem floor_dot (A B : Sq D) :
    star (FloorVec A) ⬝ᵥ FloorVec B = (Aᴴ * B).trace := by
  simp [dotProduct,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]

omit [DecidableEq Q] in
theorem floor_u_dot :
    star (FloorVec (FloorP U Q)) ⬝ᵥ FloorVec (FloorP U Q) = (Fintype.card U : ℂ) := by
  rw [floor_dot,floor_p_adj,floor_p_idem,floor_p_trace]

theorem floor_q_dot :
    star (FloorVec (1 - FloorP U Q)) ⬝ᵥ FloorVec (1 - FloorP U Q) = (Fintype.card Q : ℂ) := by
  rw [floor_dot,conjTranspose_sub,conjTranspose_one,floor_p_adj,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,floor_p_idem,sub_self,sub_zero,
    trace_sub,trace_one,floor_p_trace]
  simp

theorem floor_q_orth :
    FloorH U Q *ᵥ FloorVec (1 - FloorP U Q) = 0 := by
  rw [floor_h_mulvec,Matrix.mul_sub,Matrix.mul_one,floor_p_idem,sub_self]
  rfl

theorem floor_fixed :
    FloorH U Q *ᵥ FloorVec (FloorP U Q) = FloorVec (FloorP U Q) := by
  rw [floor_h_mulvec,floor_p_idem]

omit [Fintype D] [DecidableEq D] in
theorem floor_vec_sub (A B : Sq D) :
    FloorVec (A - B) = FloorVec A - FloorVec B := rfl

omit [DecidableEq D] in
theorem floor_vec_act (x y : D → ℂ) :
    vecProj x *ᵥ y = (star x ⬝ᵥ y) • x := by
  rw [vecProj,vecMulVec_mulVec]
  ext i
  change x i * _ = _ * x i
  rw [mul_comm]
  rfl

omit [DecidableEq D] in
theorem floor_vec_square (x : D → ℂ) :
    vecProj x * vecProj x = (star x ⬝ᵥ x) • vecProj x := by
  rw [vecProj,vecMulVec_mul_vecMulVec,vecMulVec_smul]

omit [DecidableEq D] in
theorem floor_vec_left {A : Sq D} {x : D → ℂ} (h : A *ᵥ x = x) :
    A * vecProj x = vecProj x := by
  rw [vecProj,mul_vecMulVec,h]

omit [DecidableEq D] in
theorem floor_vec_right {A : Sq D} {x : D → ℂ} (ha : Aᴴ = A) (h : A *ᵥ x = x) :
    vecProj x * A = vecProj x := by
  have hh := congrArg Matrix.conjTranspose (floor_vec_left h)
  rwa [conjTranspose_mul,(vecProj_posSemidef _).1.eq,ha] at hh

end NoncommutingTargetRates
