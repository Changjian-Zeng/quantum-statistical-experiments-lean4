import FormBase
import OrdinaryLaw
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 480000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

variable {A B : Sq D}

theorem square_pd (ha : A.PosDef) : (A^2).PosDef := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr
  rw [ha.isHermitian.eq] at h
  rw [sq]
  exact h (ha.isUnit.mul ha.isUnit)

theorem sandwich_back (ha : A.PosDef) (hb : B.PosDef) :
    A * (A * B⁻¹ * A)⁻¹ * A = B := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
  have v := (Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit
  have e : (A * B⁻¹ * A)⁻¹ = A⁻¹ * B * A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc,Matrix.mul_assoc A⁻¹,← Matrix.mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv _ u,Matrix.one_mul,Matrix.mul_assoc A,← Matrix.mul_assoc B⁻¹,
      Matrix.nonsing_inv_mul _ v,Matrix.one_mul,Matrix.mul_nonsing_inv _ u]
  rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,Matrix.mul_one]

def minusAt (b : L) (X : L → Sq D) (i : L) : Sq D := by
  classical
  exact if i = b then (X b)^2 else X b * ((X i)^2)⁻¹ * X b

theorem minus_base (b : L) (X : L → Sq D) : minusAt b X b = (X b)^2 := by
  simp [minusAt]

theorem minus_other (b : L) (X : L → Sq D) {i : L} (hi : i ≠ b) :
    minusAt b X i = X b * ((X i)^2)⁻¹ * X b := by simp [minusAt,hi]

theorem minus_pos (b : L) {X : L → Sq D} (hx : ∀ i, (X i).PosDef) (i : L) :
    (minusAt b X i).PosDef := by
  by_cases e : i = b
  · rw [e,minus_base]
    exact square_pd (hx b)
  have h := form_sandwich_pos (square_pd (hx b)) (square_pd (hx i))
  rw [CFC.sqrt_sq _ (hx b).posSemidef.nonneg] at h
  rwa [minus_other b X e]

def minusInput (b : L) (X : Packet L) : Packet L :=
  packetOf (minusAt b X.val) (minus_pos b X.hp)

theorem minus_recover (b : L) (X : Packet L) : factors b (minusInput b X) = X := by
  have e : formAt b (minusAt b X.val) = X.val := by
    funext i
    by_cases h : i = b
    · rw [h,form_at_base,minus_base,CFC.sqrt_sq _ (X.hp b).posSemidef.nonneg]
    rw [form_at_other b _ h, minus_base, minus_other b _ h,
      CFC.sqrt_sq _ (X.hp b).posSemidef.nonneg, sandwich_back (X.hp b) (square_pd (X.hp i)),
      CFC.sqrt_sq _ (X.hp i).posSemidef.nonneg]
  change packetOf (formAt b (minusAt b X.val)) _ = packetOf X.val X.hp
  unfold packetOf
  congr 1

end CongruentForms
#print axioms CongruentForms.square_pd
#print axioms CongruentForms.sandwich_back
#print axioms CongruentForms.minusAt
#print axioms CongruentForms.minus_base
#print axioms CongruentForms.minus_other
#print axioms CongruentForms.minus_pos
#print axioms CongruentForms.minusInput
#print axioms CongruentForms.minus_recover
