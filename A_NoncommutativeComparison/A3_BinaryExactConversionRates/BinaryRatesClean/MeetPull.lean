import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

def CommonProj {I : Type} [Fintype I] (P Q R : Sq I) : Prop :=
  R.IsHermitian ∧ R * R = R ∧ P * R = R ∧ Q * R = R ∧
  ∀ x : I → ℂ, P *ᵥ x = x → Q *ᵥ x = x → R *ᵥ x = x

variable {I O : Type} [Fintype I] [Fintype O] {P Q R : Sq I} {A B T : Sq O}
    {V : Matrix I O ℂ}

omit [Fintype O] in
theorem meet_columns (h : CommonProj P Q R) (hp : P * V = V) (hq : Q * V = V) :
    R * V = V := by
  ext i j : 1
  have a : P *ᵥ (fun x => V x j) = (fun x => V x j) := by
    funext k
    exact congrArg (fun M => M k j) hp
  have b : Q *ᵥ (fun x => V x j) = (fun x => V x j) := by
    funext k
    exact congrArg (fun M => M k j) hq
  exact congrFun (h.2.2.2.2 _ a b) i

theorem meet_pull_left (h : CommonProj P Q R) (k : CommonProj A B T)
    (hv : P * V = V * A) (hw : Q * V = V * B) : R * (V * T) = V * T := by
  apply meet_columns h
  · rw [← Matrix.mul_assoc, hv, Matrix.mul_assoc, k.2.2.1]
  · rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc, k.2.2.2.1]

theorem meet_pull (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (h : CommonProj P Q R)
    (k : CommonProj A B T) (hv : P * V = V * A) (hw : Q * V = V * B) :
    R * V = V * T := by
  have av : A * Vᴴ = Vᴴ * P := by
    simpa only [conjTranspose_mul, ha.eq, hp.eq] using congrArg Matrix.conjTranspose hv.symm
  have bv : B * Vᴴ = Vᴴ * Q := by
    simpa only [conjTranspose_mul, hb.eq, hq.eq] using congrArg Matrix.conjTranspose hw.symm
  have right : R * V * T = R * V := by
    simpa only [conjTranspose_mul, h.1.eq, k.1.eq, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (meet_pull_left k h av bv)
  rw [← right, Matrix.mul_assoc, meet_pull_left h k hv hw]

end WordFixed

#print axioms WordFixed.CommonProj
#print axioms WordFixed.meet_columns
#print axioms WordFixed.meet_pull_left
#print axioms WordFixed.meet_pull
