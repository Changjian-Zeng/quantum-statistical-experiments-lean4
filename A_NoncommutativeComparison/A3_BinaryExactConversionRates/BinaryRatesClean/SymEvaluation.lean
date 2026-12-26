import TiltGram

noncomputable section
namespace SphereMoments
open Matrix QCert CongruentForms CircleLimits RayForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sym_dot (z : D → ℂ) (m : ℕ) (v : ↥(typeSet D m) → ℂ) :
    star (symColumn D m *ᵥ v) ⬝ᵥ wordVector z m = star v ⬝ᵥ pureCoord m z := by
  have e : wordVector z m = symColumn D m *ᵥ pureCoord m z := (pure_expand z m).symm
  rw [e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, sym_iso, one_mulVec]

theorem pure_inner (x z : D → ℂ) (m : ℕ) :
    star (pureCoord m x) ⬝ᵥ pureCoord m z = (star x ⬝ᵥ z)^m := by
  rw [← sym_dot, pure_expand, dotProduct, dotProduct, Fintype.sum_pow]
  simp only [Pi.star_apply, Complex.star_def, map_prod, wordVector, Finset.prod_mul_distrib]

theorem pure_unit_coord {x : D → ℂ} (u : star x ⬝ᵥ x = 1) (m : ℕ) :
    star (pureCoord m x) ⬝ᵥ pureCoord m x = 1 := by
  rw [pure_inner, u, one_pow]

theorem sym_amplitude (z : D → ℂ) (m : ℕ) (v : ↥(typeSet D m) → ℂ) :
    amplitude z m (symColumn D m *ᵥ v) = ‖star v ⬝ᵥ pureCoord m z‖^2 := by
  rw [amplitude, sym_dot]

theorem constant_amplitude (x z : D → ℂ) (m : ℕ) :
    amplitude z m (symColumn D m *ᵥ pureCoord m x) = ‖star x ⬝ᵥ z‖^(2*m) := by
  rw [sym_amplitude, pure_inner, norm_pow, ← pow_mul, Nat.mul_comm m 2]

end SphereMoments

#print axioms SphereMoments.sym_dot
#print axioms SphereMoments.pure_inner
#print axioms SphereMoments.pure_unit_coord
#print axioms SphereMoments.sym_amplitude
#print axioms SphereMoments.constant_amplitude
