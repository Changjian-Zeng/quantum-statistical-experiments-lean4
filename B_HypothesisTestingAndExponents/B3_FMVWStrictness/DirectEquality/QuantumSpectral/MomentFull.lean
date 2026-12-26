import QuantumSpectral.OrbitFlat
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A uniform quadratic estimate forces injectivity on the orbit span. -/
namespace QuantumSpectral
open Matrix
open scoped ComplexOrder

theorem moment_full {d : ℕ} {G : Set (Space d)} {P : Mat (Fin d × Fin d)} {C : ℝ}
    (h : ∀ (v : Fin d × Fin d → ℂ) (g : Space d), g ∈ G →
      ‖star v ⬝ᵥ flat g‖^2 ≤ C * (star v ⬝ᵥ P *ᵥ v).re) :
    Module.finrank ℂ (Submodule.span ℂ G) ≤ P.rank := by
  let W := Submodule.span ℂ G
  let L := P.mulVecLin.rangeRestrict.comp ((flatLinear d).toLinearMap.comp W.subtype)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro V hv
    have hz : P *ᵥ flat V.val = 0 := congrArg Subtype.val hv
    have full (Y : Space d) (hy : Y ∈ W) : (V.valᴴ * Y).trace = 0 := by
      change Y ∈ Submodule.span ℂ G at hy
      induction hy using Submodule.span_induction with
      | mem Y hY =>
        have b := h (flat V.val) Y hY
        rw [flat_dot, hz, dotProduct_zero, Complex.zero_re, mul_zero] at b
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
      | zero => rw [Matrix.mul_zero, trace_zero]
      | add _ _ _ _ ha hb => rw [Matrix.mul_add, trace_add, ha, hb, add_zero]
      | smul _ _ _ ha => rw [Matrix.mul_smul, trace_smul, ha, smul_zero]
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp (full V.val V.property))
  exact LinearMap.finrank_le_finrank_of_injective inj

end QuantumSpectral
