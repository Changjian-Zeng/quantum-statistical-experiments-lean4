import QuantumSpectral.StrongCircleBase

namespace QuantumSpectral
open MeasureTheory Set Matrix

theorem ring_injective (r : ℝ) : Function.Injective (ringPoint r) := by
  intro z w h
  have e := congrArg (fun x : RingSpace r => x.val 1 0) h
  have entry (u : Circle) : phaseFamily u 1 0 = (u:ℂ) := by
    simp only [phaseFamily, phaseState, vecMulVec_apply, Pi.star_apply]
    simp
  simp only [ring_value, Matrix.smul_apply, entry] at e
  exact Subtype.ext (smul_right_injective ℂ (Real.exp_pos (r - Real.log 2)).ne' e)

variable {r : ℝ} [MeasurableSpace (RingSpace r)] [BorelSpace (RingSpace r)]

theorem ring_embedding : MeasurableEmbedding (ringPoint r) :=
  ((ring_continuous r).isClosedEmbedding (ring_injective r)).measurableEmbedding

/-- A probability measure concentrated on the image lifts by restriction and pullback. -/
theorem ring_lift (μ : ProbabilityMeasure (RingSpace r))
    (h : ∀ᵐ x ∂(μ : Measure (RingSpace r)), x ∈ Set.range (ringPoint r)) :
    ∃ ν : ProbabilityMeasure Circle, μ = ν.map (ringPoint r) := by
  have he := ring_embedding (r := r)
  let ν : ProbabilityMeasure Circle :=
    ⟨(μ : Measure (RingSpace r)).comap (ringPoint r), he.isProbabilityMeasure_comap h⟩
  refine ⟨ν, ProbabilityMeasure.toMeasure_injective ?_⟩
  exact ((he.map_comap (μ : Measure (RingSpace r))).trans
    (Measure.restrict_eq_self_of_ae_mem h)).symm

theorem ring_map_injective :
    Function.Injective (fun ν : ProbabilityMeasure Circle => ν.map (ringPoint r)) := by
  intro μ ν h
  have he := ring_embedding (r := r)
  have e := congrArg (fun ξ : ProbabilityMeasure (RingSpace r) =>
    (ξ : Measure (RingSpace r)).comap (ringPoint r)) h
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map, he.comap_map] using e

theorem ring_diffuse {ν : ProbabilityMeasure Circle} (hn : NoAtoms (ν : Measure Circle)) :
    NoAtoms ((ν.map (ringPoint r) : ProbabilityMeasure (RingSpace r)) : Measure (RingSpace r)) := by
  have he := ring_embedding (r := r)
  change NoAtoms ((ν : Measure Circle).map (ringPoint r))
  refine noAtoms_iff_forall_exists.mpr fun s hs hpos => ?_
  rw [he.map_apply] at hpos
  obtain ⟨t,ht,hm,lo,hi⟩ := noAtoms_iff_forall_exists.mp hn _ (he.measurable hs) hpos
  refine ⟨ringPoint r '' t, image_subset_iff.mpr ht, he.measurableSet_image.mpr hm, ?_⟩
  rw [he.map_apply, he.injective.preimage_image, he.map_apply]
  exact ⟨lo, hi⟩

end QuantumSpectral
