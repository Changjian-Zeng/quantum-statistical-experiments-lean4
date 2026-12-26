import LineFamilies
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter Set Complex
variable {L : BoundaryCircle → Prop}

def circleHeight (t : BoundaryCircle) : ℝ := boundaryHeight (fourier 1 t)

theorem circle_height_regular (x : ℝ) (h : circleHeight (x:BoundaryCircle) ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ => circleHeight (y:BoundaryCircle)) x := by
  let v := fun y : ℝ => (fourier 1 (y:BoundaryCircle)).im
  have d : DifferentiableAt ℝ v x := by
    have q : DifferentiableAt ℝ (fun y : ℝ => fourier 1 (y:BoundaryCircle)) x := by
      simp only [fourier_coe_apply]
      fun_prop
    exact imCLM.differentiableAt.comp x q
  have n : (1 + v x)/(1 - v x) ≠ 0 := by
    intro he
    change Real.log ((1 + v x)/(1 - v x)) / Real.pi ≠ 0 at h
    exact h (by rw [he,Real.log_zero,zero_div])
  have k : 1 - v x ≠ 0 := by
    intro he
    exact n (by rw [he,div_zero])
  exact (((d.const_add 1).div (d.const_sub 1) k).log n).div_const _

theorem circle_height_image_null {s : Set BoundaryCircle} (h : circleLaw s = 0) :
    volume (circleHeight '' s) = 0 := by
  let S := {x : ℝ | (x:BoundaryCircle) ∈ s} ∩ Ioc (0:ℝ) (0+1)
  let H := fun x : ℝ => circleHeight (x:BoundaryCircle)
  have mp : MeasurePreserving (fun x : ℝ => (x:BoundaryCircle))
      (volume.restrict (Ioc (0:ℝ) (0+1))) circleLaw := by
    have hp := AddCircle.measurePreserving_mk 1 0
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at hp
    exact hp
  have hS : volume S = 0 := by
    have e := mp.quasiMeasurePreserving.preimage_null h
    rw [Measure.restrict_apply' measurableSet_Ioc] at e
    exact e
  let A := S ∩ {x | H x ≠ 0}
  have hA : volume A = 0 := measure_mono_null inter_subset_left hS
  have d : DifferentiableOn ℝ H A := fun x hx =>
    (circle_height_regular x hx.2).differentiableWithinAt
  have hN : volume (H '' A) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d hA
  refine measure_mono_null ?_ (measure_union_null hN (measure_singleton (0:ℝ)))
  rintro u ⟨t,ht,rfl⟩
  by_cases z : circleHeight t = 0
  · exact Or.inr z
  let x := equivIoc (1:ℝ) 0 t
  have hx : ((x.val:ℝ):BoundaryCircle) = t := AddCircle.coe_equivIoc
  have he : H x.val = circleHeight t := congrArg circleHeight hx
  exact Or.inl ⟨x.val,⟨⟨show ((x.val:ℝ):BoundaryCircle) ∈ s from hx.symm ▸ ht,x.property⟩,fun hz => z (he.symm.trans hz)⟩,he⟩

theorem height_ae_all (h : ∀ᵐ t ∂circleLaw, L t) :
    ∀ᵐ u : ℝ ∂volume, ∀ t : BoundaryCircle, circleHeight t = u → L t := by
  have e := circle_height_image_null (ae_iff.mp h)
  apply ae_iff.mpr
  refine measure_mono_null ?_ e
  intro u hu
  change ¬ ∀ t : BoundaryCircle, circleHeight t = u → L t at hu
  push Not at hu
  obtain ⟨t,ht,hn⟩ := hu
  exact ⟨t,hn,ht⟩

theorem height_character {w : ℂ} (h : ‖w‖ = 1) :
    ∃ t : BoundaryCircle, fourier 1 t = w := by
  let z : Circle := ⟨w,show w ∈ Metric.sphere (0:ℂ) 1 by rw [Metric.mem_sphere,dist_zero_right,h]⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective z
  refine ⟨t,?_⟩
  rw [fourier_one]
  rw [AddCircle.homeomorphCircle_apply] at ht
  exact congrArg (fun c : Circle => (c:ℂ)) ht

theorem strip_right_ae (h : ∀ᵐ t ∂circleLaw, L t) :
    ∀ᵐ u : ℝ ∂volume, ∃ t : BoundaryCircle,
      fourier 1 t = stripCoordinate (1 + I * u) ∧ L t := by
  filter_upwards [height_ae_all h] with u hu
  obtain ⟨t,ht⟩ := height_character (stripCoordinate_right u)
  exact ⟨t,ht,hu t (by rw [circleHeight,ht,(strip_height u).2])⟩

theorem strip_left_ae (h : ∀ᵐ t ∂circleLaw, L t) :
    ∀ᵐ u : ℝ ∂volume, ∃ t : BoundaryCircle,
      fourier 1 t = stripCoordinate (-1 + I * u) ∧ L t := by
  filter_upwards [height_ae_all h] with u hu
  obtain ⟨t,ht⟩ := height_character (stripCoordinate_left u)
  exact ⟨t,ht,hu t (by rw [circleHeight,ht,(strip_height_left u).2])⟩

end LieMemory
