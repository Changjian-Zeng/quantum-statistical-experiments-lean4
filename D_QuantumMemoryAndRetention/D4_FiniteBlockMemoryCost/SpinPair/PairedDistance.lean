import PairedSpectrum

noncomputable section
namespace PairedDistance
open Module
open scoped InnerProductSpace ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U Y : E →L[ℂ] E} {t : ℝ}

theorem tail_column (hu : 0 ≤ U) (hy : 0 ≤ Y) (ht : t ≤ 1) (x : E) :
    |(⟪x,((t : ℂ) • Y + U) x⟫_ℂ).re - (⟪x,Y x⟫_ℂ).re| ≤
      (⟪x,U x⟫_ℂ).re + (1-t) * (⟪x,Y x⟫_ℂ).re := by
  have u := column_nonneg hu x
  have y := mul_nonneg (sub_nonneg.mpr ht) (column_nonneg hy x)
  change |(⟪x,(t : ℂ) • (Y x) + U x⟫_ℂ).re - _| ≤ _
  rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact abs_le.mpr ⟨by linarith only [u],by linarith only [y]⟩

variable [FiniteDimensional ℂ E]

theorem tail_trace_bound (hu : 0 ≤ U) (hy : 0 ≤ Y) (ht : t ≤ 1) :
    traceDist ((t : ℂ) • Y + U) Y (sum_symmetric t hu hy) (target_symmetric hy) ≤
      ((LinearMap.trace ℂ E U.toLinearMap).re +
        (1-t) * (LinearMap.trace ℂ E Y.toLinearMap).re) / 2 := by
  let h := (sum_symmetric t hu hy).sub (target_symmetric hy)
  let b := h.eigenvectorBasis rfl
  unfold traceDist
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← diagonal_trace U b,← diagonal_trace Y b,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [difference_column (sum_symmetric t hu hy) (target_symmetric hy) i]
  exact tail_column hu hy ht (b i)

theorem paired_distance (hu : 0 ≤ U) (hy : 0 ≤ Y)
    (ty : LinearMap.trace ℂ E Y.toLinearMap = 1)
    (tu : LinearMap.trace ℂ E U.toLinearMap = ((1-t : ℝ) : ℂ)) (ht : t ≤ 1) :
    traceDist ((t : ℂ) • Y + U) Y (sum_symmetric t hu hy) (target_symmetric hy) ≤ 1-t := by
  apply (tail_trace_bound hu hy ht).trans_eq
  rw [ty,tu,Complex.ofReal_re,Complex.one_re]
  ring

end PairedDistance
