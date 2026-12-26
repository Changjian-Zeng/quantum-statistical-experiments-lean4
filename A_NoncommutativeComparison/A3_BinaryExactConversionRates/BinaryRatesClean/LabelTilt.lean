import LabelIntegral

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {L : Type}

def tiltPacket (W : Packet L) (y : L → ℝ) : Packet L :=
  packetOf (fun i => Real.exp (-y i) • W.val i) (fun i => (W.hp i).smul (Real.exp_pos _))

theorem inverse_exp_neg {D : Type} [Fintype D] [DecidableEq D] (A : Sq D)
    (t : ℝ) (x : D → ℂ) :
    inverseForm (Real.exp (-t) • A) x = Real.exp t * inverseForm A x := by
  have inv : (Real.exp (-t) • (1 : Sq D))⁻¹ = Real.exp t • (1 : Sq D) := by
    apply Matrix.inv_eq_right_inv
    rw [Real.exp_neg, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀
      (Real.exp_pos _).ne', Matrix.one_mul]
  have mul : Real.exp (-t) • A = (Real.exp (-t) • (1 : Sq D)) * A := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  unfold inverseForm
  rw [mul, Matrix.mul_inv_rev, inv, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

theorem tilt_form (W : Packet L) (y : L → ℝ) (i : L) (x : W.D → ℂ) :
    labelForm (tiltPacket W y) 0 i x = labelForm W y i x := by
  change Real.exp 0 * inverseForm (Real.exp (-y i) • W.val i) x =
    Real.exp (y i) * inverseForm (W.val i) x
  rw [Real.exp_zero, one_mul]
  exact inverse_exp_neg (W.val i) (y i) x

theorem tilt_energy (W : Packet L) (y : L → ℝ) (k : (Unit → ℂ) → L)
    (P : W.D → Polynomial ℂ) :
    labelEnergy (tiltPacket W y) 0 k P = labelEnergy W y k P :=
  integral_congr_ae (Filter.Eventually.of_forall fun w => tilt_form W y (k w) (vecAt P (w ())))

theorem tilt_inverse [Fintype L] (p : L → ℝ) (N : ∀ W : Packet L, Sq W.D)
    (W : Packet L) (y : L → ℝ) (x : W.D → ℂ)
    (h : N (tiltPacket W y) = Real.exp (-CircleLimits.slope p y) • N W) :
    inverseForm (N (tiltPacket W y)) x = Real.exp (CircleLimits.slope p y) * inverseForm (N W) x := by
  rw [h]
  exact inverse_exp_neg _ _ _

end SphereCalculus

#print axioms SphereCalculus.tiltPacket
#print axioms SphereCalculus.inverse_exp_neg
#print axioms SphereCalculus.tilt_form
#print axioms SphereCalculus.tilt_energy
#print axioms SphereCalculus.tilt_inverse
