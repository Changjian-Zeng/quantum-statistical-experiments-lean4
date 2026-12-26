import PositiveModes

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : BoundaryCircle → E →L[ℂ] E}
  {A : BoundarySpace E →L[ℂ] BoundarySpace E}

theorem weighted_inner_ae (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    (f g : BoundarySpace E) :
    (fun t => ⟪A f t,g t⟫_ℂ) =ᵐ[circleLaw] fun t => ⟪W t (f t),g t⟫_ℂ := by
  filter_upwards [h f] with t ht
  rw [ht]

theorem weighted_integrable (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    (f g : BoundarySpace E) :
    Integrable (fun t => ⟪W t (f t),g t⟫_ℂ) circleLaw :=
  (L2.integrable_inner (𝕜 := ℂ) (A f) g).congr (weighted_inner_ae h f g)

theorem weighted_mean (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    (f g : BoundarySpace E) :
    (∫ t, ⟪W t (f t),g t⟫_ℂ ∂circleLaw) = ⟪A f,g⟫_ℂ :=
  integral_congr_ae (weighted_inner_ae h f g).symm

theorem weighted_positive (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    {f g : BoundarySpace E} {v : E} (hg : g - circleBase E v ∈ strictModes E)
    (hf : ∀ z ∈ strictModes E, ⟪z,A f⟫_ℂ = 0) (n : ℤ) (hn : 0 < n) :
    (∫ t, fourier n t * ⟪W t (f t),g t⟫_ℂ ∂circleLaw) = 0 := by
  have hz : ⟪A f,boundaryShift n g⟫_ℂ = 0 := by
    rw [← inner_conj_symm,hf _ (shift_affine hg hn),map_zero]
  rw [shift_integral] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [h f] with t ht
  rw [ht]

theorem weighted_dual (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    {f : BoundarySpace E} (hf : ∀ z ∈ strictModes E, ⟪z,A f⟫_ℂ = 0)
    (v : E) (n : ℤ) (hn : 0 < n) :
    (∫ t, fourier n t * ⟪W t (f t),v⟫_ℂ ∂circleLaw) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (weighted_positive h
    (g := circleBase E v) (v := v) (by rw [sub_self]; exact (strictModes E).zero_mem) hf n hn)
  filter_upwards [circle_base_ae v] with t ht
  rw [ht]

theorem affine_moment {g : BoundarySpace E} {v : E}
    (hg : g - circleBase E v ∈ strictModes E) (w : E) (n : ℤ) (hn : 0 < n) :
    (∫ t, fourier n t * ⟪w,g t⟫_ℂ ∂circleLaw) = 0 := by
  have hz := strict_orthogonal (shift_affine hg hn) w
  rw [shift_integral] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [circle_base_ae w] with t ht
  rw [ht]

end LieMemory
