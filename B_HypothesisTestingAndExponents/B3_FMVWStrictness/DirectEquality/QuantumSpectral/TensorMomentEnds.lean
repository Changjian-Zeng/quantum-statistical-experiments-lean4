import QuantumSpectral.TensorMoment

/-! Two estimates for products on the horizontal coordinate boundaries. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {X Y B : Space d}

theorem moment_sq_bound (hx : Xᴴ * X ≤ 1) (hy : (Y * Yᴴ).trace.re ≤ 1) :
    sq (X * Y) ≤ 1 := by
  have le := ((test_order (posSemidef_conjTranspose_mul_self X) PosSemidef.one).mp hx
    _ (posSemidef_self_mul_conjTranspose Y))
  rw [expectation,expectation,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ Yᴴ] at le
  simpa only [sq,Matrix.conjTranspose_mul,Matrix.mul_assoc] using le.trans hy

theorem moment_gram_bound (hx : X * Xᴴ = B) (hy : Y * Yᴴ ≤ 1) :
    (X * Y) * (X * Y)ᴴ ≤ B := by
  have e := (Matrix.le_iff.mp hy).mul_mul_conjTranspose_same X
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hx,← Matrix.mul_assoc] at e
  rw [Matrix.le_iff,Matrix.conjTranspose_mul,← Matrix.mul_assoc]
  exact e

end QuantumSpectral

#print axioms QuantumSpectral.moment_sq_bound
#print axioms QuantumSpectral.moment_gram_bound
