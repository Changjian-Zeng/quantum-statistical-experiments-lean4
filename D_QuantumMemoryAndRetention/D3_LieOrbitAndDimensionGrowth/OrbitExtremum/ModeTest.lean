import NormalizedSolve
import FirstMode

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ} {W G H Y : BoundaryCircle → Space d}
  {A D : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

def testColumn (A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) (j : Fin d) :=
  boundaryShift 1 (normalizedColumn A j)

theorem testColumn_mem (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t)) (j : Fin d) :
    testColumn A j ∈ strictModes (Fiber d) := by
  have : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  have hl := field_lower hA (hw.transpose.lower.mono fun _ ht => fiber_lower ht)
  have ha := (toeplitz_map_spec (strictModes (Fiber d)) A hw.positive hl
    (circleBase (Fiber d) (unitColumn j))).1
  exact shift_affine ha zero_lt_one

theorem testColumn_integral (A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))
    (j : Fin d) (x : BoundarySpace (Fiber d)) :
    ⟪testColumn A j,x⟫_ℂ =
      ∫ t, fourier (-1) t * ⟪normalizedColumn A j t,x t⟫_ℂ ∂circleLaw := by
  rw [testColumn,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae 1 (normalizedColumn A j)] with t ht
  rw [ht,inner_smul_left,fourier_neg]

theorem StripPair.testColumn_inner (h : StripPair W G H a b) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t))
    (j : Fin d) (x : BoundarySpace (Fiber d)) :
    ⟪testColumn A j,A x⟫_ℂ =
      ∫ t, fourier (-1) t * (onFiber (G t)ᵀ (x t)) j ∂circleLaw := by
  have col : (⇑(normalizedColumn A j)) =ᵐ[circleLaw] inverseColumn (fun t => (H t)ᵀ) j := by
    rw [← h.normalized_column hw hA j]
    exact (h.transposed.inverse_memLp j).coeFn_toLp
  have e := h.transposed.inverse_inner hA j (normalizedColumn A j) col x
  rw [testColumn_integral]
  apply integral_congr_ae
  filter_upwards [e,hw.transpose.pos,hA (normalizedColumn A j),hA x] with t ht hp hj hx
  rw [hx,← fiber_hermitian hp.isHermitian,← hj,ht]
  rfl

theorem StripPair.testColumn_mode (h : StripPair W G H a b) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t))
    (hD : ∀ v, ∀ᵐ t ∂circleLaw, D v t = onFiber (Y t)ᵀ (v t)) (i j : Fin d) :
    ⟪testColumn A j,D (normalizedColumn A i)⟫_ℂ =
      firstMode (fun t => H t * Y t * (H t)ᴴ) i j := by
  rw [testColumn_integral,firstMode,of_apply,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [h.normalized_columns hw hA,hD (normalizedColumn A i)] with t ht hi
  rw [hi,← column_pair (normalizedColumn A) t (Y t)ᵀ j i,ht,
    show ((H t)ᵀ)ᴴ = ((H t)ᴴ)ᵀ from rfl,← transpose_mul,← transpose_mul,
    transpose_apply,smul_eq_mul,Matrix.mul_assoc]

end LieMemory
