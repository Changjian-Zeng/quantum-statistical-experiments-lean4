import GramPreparation

noncomputable section
namespace PairedDistance
open Module
open scoped InnerProductSpace ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U Y W A : E →L[ℂ] E}

theorem target_symmetric (hy : 0 ≤ Y) : Y.toLinearMap.IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hy).isSymmetric

theorem sum_symmetric (t : ℝ) (hu : 0 ≤ U) (hy : 0 ≤ Y) :
    ((t : ℂ) • Y + U).toLinearMap.IsSymmetric :=
  (LinearMap.IsSymmetric.smul (Complex.conj_ofReal t) (target_symmetric hy)).add
    (target_symmetric hu)

theorem column_nonneg (hy : 0 ≤ Y) (x : E) : 0 ≤ (⟪x,Y x⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hy).re_inner_nonneg_right x

variable [FiniteDimensional ℂ E]

def traceDist (W A : E →L[ℂ] E) (hw : W.toLinearMap.IsSymmetric)
    (ha : A.toLinearMap.IsSymmetric) : ℝ :=
  (∑ i : Fin (finrank ℂ E), |(hw.sub ha).eigenvalues rfl i|) / 2

omit [FiniteDimensional ℂ E] in
theorem diagonal_trace {J : Type} [Fintype J] (T : E →L[ℂ] E)
    (b : OrthonormalBasis J ℂ E) :
    ∑ i, (⟪b i,T (b i)⟫_ℂ).re = (LinearMap.trace ℂ E T.toLinearMap).re := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b,Complex.re_sum]
  rfl

theorem difference_column (hw : W.toLinearMap.IsSymmetric) (ha : A.toLinearMap.IsSymmetric)
    (i : Fin (finrank ℂ E)) :
    let x := (hw.sub ha).eigenvectorBasis rfl i
    (hw.sub ha).eigenvalues rfl i = (⟪x,W x⟫_ℂ).re - (⟪x,A x⟫_ℂ).re := by
  let h := hw.sub ha
  let x := h.eigenvectorBasis rfl i
  have e : W x - A x = (h.eigenvalues rfl i : ℂ) • x := h.apply_eigenvectorBasis rfl i
  have a : ‖x‖ = 1 := (h.eigenvectorBasis rfl).orthonormal.1 i
  change h.eigenvalues rfl i = (⟪x,W x⟫_ℂ).re - (⟪x,A x⟫_ℂ).re
  rw [← Complex.sub_re,← inner_sub_right,e,inner_smul_right,inner_self_eq_norm_sq_to_K,a]
  simp

end PairedDistance
