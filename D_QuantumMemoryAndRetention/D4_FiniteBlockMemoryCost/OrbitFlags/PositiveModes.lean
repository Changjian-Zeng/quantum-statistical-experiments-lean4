import CircleMultipliers
noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def strictModes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℂ (BoundarySpace E) where
  carrier := {f | ∀ n : ℤ, 0 ≤ n → ∀ v : E, ⟪circleBase E v, boundaryShift n f⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg n hn v
    rw [map_add,inner_add_right,hf n hn v,hg n hn v,add_zero]
  smul_mem' := by
    intro c f hf n hn v
    rw [map_smul,inner_smul_right,hf n hn v,mul_zero]

theorem strict_closed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsClosed (strictModes E : Set (BoundarySpace E)) := by
  change IsClosed {f : BoundarySpace E | ∀ n : ℤ, 0 ≤ n → ∀ v : E,
    ⟪circleBase E v,boundaryShift n f⟫_ℂ = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun v =>
    isClosed_eq (continuous_const.inner (boundaryShift n).continuous) continuous_const

theorem strict_orthogonal {f : BoundarySpace E} (hf : f ∈ strictModes E) (v : E) :
    ⟪circleBase E v,f⟫_ℂ = 0 := by
  simpa only [shift_zero] using hf 0 le_rfl v

theorem strict_shift {f : BoundarySpace E} (hf : f ∈ strictModes E)
    {n : ℤ} (hn : 0 ≤ n) : boundaryShift n f ∈ strictModes E := by
  intro m hm v
  rw [shift_add]
  exact hf _ (add_nonneg hm hn) _

theorem shift_integral (n : ℤ) (f g : BoundarySpace E) :
    ⟪g,boundaryShift n f⟫_ℂ = ∫ t, fourier n t * ⟪g t,f t⟫_ℂ ∂circleLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae n f] with t ht
  rw [ht,inner_smul_right]

theorem positive_base (v : E) {n : ℤ} (hn : 0 < n) :
    boundaryShift n (circleBase E v) ∈ strictModes E := by
  intro m hm w
  rw [shift_add,shift_integral]
  have hh : fourierCoeff (fun _ : BoundaryCircle => ⟪w,v⟫_ℂ) (-(m+n)) = 0 := by
    rw [fourierCoeff_const,Pi.single_eq_of_ne (by omega)]
  rw [fourierCoeff,neg_neg] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [circle_base_ae w,circle_base_ae v] with t h i
  rw [h,i,smul_eq_mul]

theorem shift_affine {f : BoundarySpace E} {v : E} (hf : f - circleBase E v ∈ strictModes E)
    {n : ℤ} (hn : 0 < n) : boundaryShift n f ∈ strictModes E := by
  have h := (strictModes E).add_mem (strict_shift hf hn.le) (positive_base v hn)
  rwa [← map_add,sub_add_cancel] at h

theorem affine_norm {f : BoundarySpace E} {v : E} (hf : f - circleBase E v ∈ strictModes E) :
    ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := strict_orthogonal hf v
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    (circleBase E v) (f - circleBase E v) h
  rw [add_sub_cancel,circle_base_norm] at hx
  simp only [← sq] at hx
  rw [hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

end LieMemory
