import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QCert JointGrid CongruentForms
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {L : Type} {X Y : Packet L} {U : Matrix Y.D X.D ℂ}

theorem plus_transport (e : ∀ i, U * X.val i = Y.val i * U) (i : L) :
    U * (show Sq X.D from (plusInput X).val i) =
      (show Sq Y.D from (plusInput Y).val i) * U := by
  change U * ((X.val i)ᴴ * X.val i)⁻¹ = ((Y.val i)ᴴ * Y.val i)⁻¹ * U
  have h : U * ((X.val i)ᴴ * X.val i) = ((Y.val i)ᴴ * Y.val i) * U := by
    rw [(X.hp i).isHermitian.eq, (Y.hp i).isHermitian.eq, ← Matrix.mul_assoc,
      e i, Matrix.mul_assoc, e i, Matrix.mul_assoc]
  have a := (Matrix.isUnit_iff_isUnit_det _).mp (plus_gram_pos (X.hp i)).isUnit
  have b := (Matrix.isUnit_iff_isUnit_det _).mp (plus_gram_pos (Y.hp i)).isUnit
  let A := (X.val i)ᴴ * X.val i
  let B := (Y.val i)ᴴ * Y.val i
  calc
    _ = (B⁻¹ * B) * (U * A⁻¹) := by rw [Matrix.nonsing_inv_mul B b, Matrix.one_mul]
    _ = _ := by
      change U * A = B * U at h
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, ← h, Matrix.mul_assoc U,
        Matrix.mul_nonsing_inv A a, Matrix.mul_one]

theorem minus_transport (e : ∀ i, U * X.val i = Y.val i * U) (l i : L) :
    U * (show Sq X.D from (minusInput l X).val i) =
      (show Sq Y.D from (minusInput l Y).val i) * U := by
  change U * minusAt l X.val i = minusAt l Y.val i * U
  by_cases eq : i = l
  · rw [eq, minus_base, minus_base, sq, sq, ← Matrix.mul_assoc, e l, Matrix.mul_assoc,
      e l, Matrix.mul_assoc]
  have q := plus_transport e i
  change U * ((X.val i)ᴴ * X.val i)⁻¹ = ((Y.val i)ᴴ * Y.val i)⁻¹ * U at q
  rw [(X.hp i).isHermitian.eq, (Y.hp i).isHermitian.eq, ← sq, ← sq] at q
  rw [minus_other l X.val eq, minus_other l Y.val eq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e l, Matrix.mul_assoc _ U, q, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ U, e l, ← Matrix.mul_assoc _ (Y.val l) U]

end SlopeForms
#print axioms SlopeForms.plus_transport
#print axioms SlopeForms.minus_transport
