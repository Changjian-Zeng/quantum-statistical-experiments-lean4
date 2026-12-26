import QuantumSpectral.PathSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Any sample detecting every nonzero evaluation has at least the span dimension. -/
namespace QuantumSpectral
open Matrix
open scoped ComplexOrder

theorem sample_lower {d : ℕ} {G : Set (Space d)} (F : Finset (Space d))
    (h : ∀ V : Space d, (∀ x ∈ F, (Vᴴ * x).trace = 0) → ∀ g ∈ G, (Vᴴ * g).trace = 0) :
    Module.finrank ℂ (Submodule.span ℂ G) ≤ F.card := by
  let W := Submodule.span ℂ G
  let L : W →ₗ[ℂ] (↥F → ℂ) :=
    { toFun := fun V x => (x.valᴴ * V.val).trace
      map_add' := by
        intro V Y
        funext x
        exact congrArg trace (Matrix.mul_add x.valᴴ V.val Y.val) |>.trans (trace_add _ _)
      map_smul' := by
        intro c V
        funext x
        exact congrArg trace (Matrix.mul_smul x.valᴴ c V.val) |>.trans (trace_smul _ _) }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro V hv
    have sampled (x) (hx : x ∈ F) : (V.valᴴ * x).trace = 0 := by
      have hz : (xᴴ * V.val).trace = 0 := congrFun hv ⟨x,hx⟩
      simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        star_zero] using congrArg star hz
    have full (Y : Space d) (hy : Y ∈ W) : (V.valᴴ * Y).trace = 0 := by
      change Y ∈ Submodule.span ℂ G at hy
      induction hy using Submodule.span_induction with
      | mem Y hY => exact h V.val sampled Y hY
      | zero => rw [Matrix.mul_zero, trace_zero]
      | add _ _ _ _ ha hb => rw [Matrix.mul_add, trace_add, ha, hb, add_zero]
      | smul _ _ _ ha => rw [Matrix.mul_smul, trace_smul, ha, smul_zero]
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp (full V.val V.property))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_pi (R := ℂ), Fintype.card_coe] at dim

end QuantumSpectral
