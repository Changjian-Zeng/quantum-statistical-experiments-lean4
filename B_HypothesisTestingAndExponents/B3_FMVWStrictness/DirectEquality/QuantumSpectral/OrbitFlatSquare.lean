import QuantumSpectral.OrbitFlat
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Convert a quadratic form commuting with left multiplication to a single test. -/
noncomputable section
namespace QuantumSpectral

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {P : Mat (Fin d × Fin d)}

def orbitRoot (P : Mat (Fin d × Fin d)) (V : Space d) : Space d :=
  unflat (CFC.sqrt P *ᵥ flat V)

private theorem root_form (hp : P.PosSemidef) (v : Fin d × Fin d → ℂ) :
    star v ⬝ᵥ P *ᵥ v = star (CFC.sqrt P *ᵥ v) ⬝ᵥ (CFC.sqrt P *ᵥ v) := by
  have hs : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
    (CFC.sqrt_nonneg P).posSemidef.isHermitian
  rw [star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hp.nonneg]

/-- The factor is fixed before the input matrix is chosen. -/
theorem orbit_root_trace (hp : P.PosSemidef) (V X : Space d)
    (hc : Commute P (leftMat Xᴴ)) :
    star (flat (Xᴴ * V)) ⬝ᵥ P *ᵥ flat (Xᴴ * V) =
      ((orbitRoot P V * (orbitRoot P V)ᴴ) * (X * Xᴴ)).trace := by
  have hs : Commute (CFC.sqrt P) (leftMat Xᴴ) := by
    rw [CFC.sqrt_eq_cfc]
    exact hc.cfc_nnreal NNReal.sqrt
  have he : CFC.sqrt P *ᵥ flat (Xᴴ * V) = flat (Xᴴ * orbitRoot P V) := by
    rw [← leftMat_mulVec_flat, mulVec_mulVec, hs.eq, ← mulVec_mulVec,
      ← leftMat_mulVec_flat, orbitRoot, flat_unflat]
  rw [root_form hp, he, flat_dot, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (orbitRoot P V)ᴴ X Xᴴ, Matrix.trace_mul_cycle]

theorem orbit_flat_square (hp : P.PosSemidef) (V : Space d) :
    ∃ W : Space d, ∀ X : Space d, Commute P (leftMat Xᴴ) →
      (star (flat (Xᴴ * V)) ⬝ᵥ P *ᵥ flat (Xᴴ * V)).re =
        ((W * Wᴴ) * (X * Xᴴ)).trace.re :=
  ⟨orbitRoot P V, fun X hc => congrArg Complex.re (orbit_root_trace hp V X hc)⟩

end QuantumSpectral
