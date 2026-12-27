import ModeEval
import NormalizedSolve

noncomputable section
namespace LieMemory
open MeasureTheory Matrix AddCircle Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

variable {d : ℕ}

local instance strictProjectionComplete (d : ℕ) : CompleteSpace (strictModes (Fiber d)) :=
  (strict_closed (Fiber d)).completeSpace_coe

theorem column_identity_lower (x : BoundarySpace (Fiber d)) :
    1 * ‖x‖ ^ 2 ≤
      (⟪x,(1 : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) x⟫_ℂ).re := by
  change 1 * ‖x‖ ^ 2 ≤ (⟪x,x⟫_ℂ).re
  rw [one_mul,← RCLike.re_to_complex,inner_self_eq_norm_sq]

theorem normalizedColumn_one (j : Fin d) :
    normalizedColumn (1 : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) j =
      circleBase (Fiber d) (unitColumn j) := by
  symm
  apply toeplitz_unique (strictModes (Fiber d)) 1 zero_lt_one column_identity_lower
    (circleBase (Fiber d) (unitColumn j)) (circleBase (Fiber d) (unitColumn j))
  · rw [sub_self]
    exact Submodule.zero_mem _
  · intro y hy
    change ⟪y,circleBase (Fiber d) (unitColumn j)⟫_ℂ = 0
    rw [← inner_conj_symm,strict_orthogonal hy,map_zero]

theorem modeRead_shifted (f : Fin d → BoundarySpace (Fiber d)) (i j : Fin d) :
    modeRead d f i j = ⟪boundaryShift 1 (circleBase (Fiber d) (unitColumn j)),f i⟫_ℂ := by
  rw [modeRead_apply,shift_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae 1 (circleBase (Fiber d) (unitColumn j))] with t ht
  rw [ht,inner_smul_left,fourier_neg]

theorem modeRead_green_one (f : Fin d → BoundarySpace (Fiber d)) :
    modeRead d (fun j => toeplitzGreen (strictModes (Fiber d)) 1 (f j)) = modeRead d f := by
  apply Matrix.ext
  intro i j
  rw [modeRead_shifted,modeRead_shifted]
  exact toeplitz_green_eq (strictModes (Fiber d)) 1 zero_lt_one column_identity_lower
    (f i) _ (positive_base (unitColumn j) zero_lt_one)

theorem modeRead_green_multiplier
    {D : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}
    {W : BoundaryCircle → Space d}
    (hD : ∀ v, ∀ᵐ t ∂circleLaw, D v t = onFiber (W t)ᵀ (v t)) :
    modeRead d (fun j => toeplitzGreen (strictModes (Fiber d)) 1
      (D (normalizedColumn 1 j))) = firstMode W := by
  simp only [normalizedColumn_one]
  rw [modeRead_green_one (fun j => D (circleBase (Fiber d) (unitColumn j)))]
  apply modeRead_eq
  have u : ∀ᵐ t ∂circleLaw, ∀ j : Fin d, D (circleBase (Fiber d) (unitColumn j)) t =
      onFiber (W t)ᵀ (unitColumn j) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hD (circleBase (Fiber d) (unitColumn j)),circle_base_ae (unitColumn j)]
      with t ht hc
    rw [ht,hc]
  filter_upwards [u] with t ht
  apply Matrix.ext
  intro i j
  rw [boundaryColumns,Matrix.of_apply,ht j]
  change ((W t)ᵀ *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

end LieMemory
