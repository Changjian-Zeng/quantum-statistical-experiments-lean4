import RectangularOrder
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

variable {E : Type} [Fintype E] [DecidableEq E] {A : Sq D} {B : Sq E}
    {R : Matrix E D ℂ}

omit [DecidableEq E] in
theorem compression_fixed (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : Rᴴ*R = 1) (p : Rᴴ*B*R = A) (q : Rᴴ*(B*B)*R = A*A) : B*R = R*A := by
  have e : (B*R-R*A)ᴴ * (B*R-R*A) = 0 := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc Rᴴ B B,
      q,← Matrix.mul_assoc,p,Matrix.mul_assoc A Rᴴ,Matrix.mul_assoc A Rᴴ,
      ← Matrix.mul_assoc Rᴴ B,p,← Matrix.mul_assoc Rᴴ R,h,Matrix.one_mul]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp e)

theorem compression_le (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Rᴴ*R = 1) (p : Rᴴ*B*R = A) (q : Rᴴ*(B*B)*R = A*A) :
    R * A * Rᴴ ≤ B := by
  have e := compression_fixed ha.isHermitian hb.isHermitian h p q
  have r : Rᴴ*B = A*Rᴴ := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hb.isHermitian.eq]
      using congrArg Matrix.conjTranspose e
  have pos := hb.mul_mul_conjTranspose_same (1 - R*Rᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_assoc R Rᴴ B,r,← Matrix.mul_assoc,← Matrix.mul_assoc B,e,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Rᴴ R,h,Matrix.mul_one] at pos
  apply Matrix.le_iff.mpr
  simpa only [sub_self,sub_zero] using pos

end CongruentForms
#print axioms CongruentForms.compression_fixed
#print axioms CongruentForms.compression_le
