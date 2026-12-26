import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate

abbrev BoundaryCircle := AddCircle (1:ℝ)
abbrev circleLaw : Measure BoundaryCircle := haarAddCircle
abbrev BoundarySpace (E : Type) [NormedAddCommGroup E] := Lp E 2 circleLaw

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : BoundaryCircle → E →L[ℂ] E} {a b : ℝ}

theorem lift_field (hw : AEStronglyMeasurable W circleLaw)
    (hb : ∀ᵐ t ∂circleLaw, ∀ v, ‖W t v‖ ≤ b * ‖v‖) :
    ∃ A : BoundarySpace E →L[ℂ] BoundarySpace E,
      ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t) := by
  have hp (f : BoundarySpace E) : MemLp (fun t => W t (f t)) 2 circleLaw := by
    apply (Lp.memLp f).of_le_mul (c := b)
    · exact (show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) by fun_prop
        ).comp_aestronglyMeasurable₂ hw (Lp.aestronglyMeasurable f)
    exact hb.mono fun t h => h (f t)
  let T := fun f : BoundarySpace E => (hp f).toLp _
  have ht (f : BoundarySpace E) : ∀ᵐ t ∂circleLaw, T f t = W t (f t) := (hp f).coeFn_toLp
  let L : BoundarySpace E →ₗ[ℂ] BoundarySpace E := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [ht (f+g), Lp.coeFn_add f g, Lp.coeFn_add (T f) (T g), ht f, ht g]
        with t h i j k l
      rw [h,i,Pi.add_apply,map_add,j,Pi.add_apply,k,l]
    map_smul' := by
      intro c f
      apply Lp.ext
      change T (c • f) =ᵐ[circleLaw] ⇑(c • T f)
      filter_upwards [ht (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (T f), ht f]
        with t h i j k
      rw [h,i,Pi.smul_apply,map_smul,j,Pi.smul_apply,k] }
  have hl (f) : ‖L f‖ ≤ b * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht f,hb] with t h h'
    change ‖T f t‖ ≤ _
    rw [h]
    exact h' _
  exact ⟨L.mkContinuous b hl,ht⟩

variable {A : BoundarySpace E →L[ℂ] BoundarySpace E}

theorem field_symmetric (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    (hs : ∀ᵐ t ∂circleLaw, ∀ v w, ⟪W t v,w⟫_ℂ = ⟪v,W t w⟫_ℂ)
    (f g : BoundarySpace E) : ⟪A f,g⟫_ℂ = ⟪f,A g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h f,h g,hs] with t hf hg hw
  rw [hf,hg,hw]

theorem field_lower (h : ∀ f, ∀ᵐ t ∂circleLaw, A f t = W t (f t))
    (hc : ∀ᵐ t ∂circleLaw, ∀ v, a * ‖v‖^2 ≤ (⟪v,W t v⟫_ℂ).re)
    (f : BoundarySpace E) : a * ‖f‖^2 ≤ (⟪f,A f⟫_ℂ).re := by
  change a * ‖f‖^2 ≤ RCLike.re ⟪f,A f⟫_ℂ
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,L2.inner_def,
    ← integral_re (L2.integrable_inner f f),← integral_re (L2.integrable_inner f (A f)),
    ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) f f).re.const_mul _)
    (L2.integrable_inner (𝕜 := ℂ) f (A f)).re ?_
  filter_upwards [h f,hc] with t hf hc'
  rw [hf,inner_self_eq_norm_sq]
  exact hc' _

def circleBase (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →L[ℂ] BoundarySpace E := Lp.constL 2 circleLaw ℂ

theorem circle_base_ae (v : E) : ∀ᵐ t ∂circleLaw, circleBase E v t = v :=
  Lp.coeFn_const 2 circleLaw v

theorem circle_base_norm (v : E) : ‖circleBase E v‖ = ‖v‖ := by
  change ‖Lp.const 2 circleLaw v‖ = _
  rw [Lp.norm_const _ _ _ (by norm_num)]
  simp [Measure.real]

theorem shift_exists (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℤ) :
    ∃ A : BoundarySpace E →L[ℂ] BoundarySpace E,
      ∀ f, ∀ᵐ t ∂circleLaw, A f t = fourier n t • f t := by
  let W := fun t : BoundaryCircle => fourier n t • ContinuousLinearMap.id ℂ E
  refine lift_field (W := W) (b := 1) ?_ ?_
  · exact ((fourier n).continuous.smul continuous_const).aestronglyMeasurable
  refine Eventually.of_forall fun t v => ?_
  change ‖fourier n t • v‖ ≤ _
  rw [norm_smul,show ‖fourier n t‖ = 1 from Circle.norm_coe _]

def boundaryShift (n : ℤ) : BoundarySpace E →L[ℂ] BoundarySpace E :=
  (shift_exists E n).choose

theorem shift_ae (n : ℤ) (f : BoundarySpace E) :
    ∀ᵐ t ∂circleLaw, boundaryShift n f t = fourier n t • f t :=
  (shift_exists E n).choose_spec f

theorem shift_add (n m : ℤ) (f : BoundarySpace E) :
    boundaryShift n (boundaryShift m f) = boundaryShift (n+m) f := by
  apply Lp.ext
  filter_upwards [shift_ae n (boundaryShift m f),shift_ae m f,shift_ae (n+m) f] with t h i j
  rw [h,i,j,fourier_add,mul_smul]

theorem shift_zero (f : BoundarySpace E) : boundaryShift 0 f = f := by
  apply Lp.ext
  filter_upwards [shift_ae 0 f] with t h
  rw [h,fourier_zero,one_smul]

end LieMemory
