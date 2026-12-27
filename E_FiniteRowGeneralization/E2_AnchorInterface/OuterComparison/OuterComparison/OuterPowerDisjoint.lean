import OuterComparison.OuterPower

/-! Orthogonality of two exterior compressions persists on every block.
The individual states may have coherence between the two sectors. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B P R : Sq I}

theorem outer_disjoint_middle (h : P.IsHermitian) (e : P * P = P)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hz : (P * A * P) * (P * B * P) = 0) : A * P * B = 0 := by
  have cut {X Y : Sq I} (hx : X.PosSemidef) (z : P * X * P * Y = 0) : X * P * Y = 0 := by
    obtain ⟨S,s⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
    rw [Matrix.star_eq_conjTranspose] at s
    have t : S * P * Y = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,conjTranspose_mul,h.eq]
      calc
        _ = Yᴴ * (P * X * P * Y) := by simp only [s,Matrix.mul_assoc]
        _ = 0 := by rw [z,Matrix.mul_zero]
    rw [s, Matrix.mul_assoc Sᴴ, Matrix.mul_assoc Sᴴ, t, Matrix.mul_zero]
  have u := cut ha hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc A P P, e] at u
  have v := congrArg Matrix.conjTranspose u
  simp only [conjTranspose_mul, h.eq, ha.1.eq, hb.1.eq, conjTranspose_zero,
    ← Matrix.mul_assoc] at v
  have w := congrArg Matrix.conjTranspose (cut hb v)
  simpa only [conjTranspose_mul, h.eq, ha.1.eq, hb.1.eq, conjTranspose_zero,
    ← Matrix.mul_assoc] using w

theorem outer_power_disjoint (hr : IsQuantumState R) (hp : OuterProjection R P)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hz : (P * A * P) * (P * B * P) = 0) (n : ℕ) :
    let D := outerPower P n
    (D * tensorPowerMat A n * D) * (D * tensorPowerMat B n * D) = 0 := by
  have u : A * (1 - P) * B = A * B := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      outer_disjoint_middle hp.1 hp.2.1 ha.1 hb.1 hz,sub_zero]
  have t : tensorPowerMat A n * outerPower P n * tensorPowerMat B n = 0 := by
    rw [outerPower, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, tensorPowerMat_mul,
      tensorPowerMat_mul, tensorPowerMat_mul, u, sub_self]
  have d := (outer_power_projection hr hp n).2.1
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (outerPower P n) (outerPower P n),
    d, Matrix.mul_assoc (outerPower P n) (tensorPowerMat A n),
    Matrix.mul_assoc (outerPower P n) _ (tensorPowerMat B n), t, Matrix.mul_zero, Matrix.zero_mul]

end QuantumCommon
