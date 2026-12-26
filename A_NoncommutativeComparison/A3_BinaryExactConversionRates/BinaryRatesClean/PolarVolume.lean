import SplitConclusion
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace SphereMoments
open MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G]

theorem polar_integrable_iff (F : E → G) :
    Integrable F μ ↔
      Integrable (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => F (z.2.val • z.1.val))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  let g := fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
    F ((homeomorphUnitSphereProd E).symm z).val
  have e := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (g := g) (Homeomorph.measurableEmbedding _)
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := μ) 0, ← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  simp only [g, Function.comp_def, Homeomorph.symm_apply_apply] at e
  simp only [homeomorphUnitSphereProd_symm_apply_coe] at e
  exact e

variable [NormedSpace ℝ G]

theorem polar_joint (F : E → G) :
    (∫ x, F x ∂μ) = ∫ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F (z.2.val • z.1.val)
      ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  let g := fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
    F ((homeomorphUnitSphereProd E).symm z).val
  have e := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) g
  simp only [g, Homeomorph.symm_apply_apply] at e
  simp only [homeomorphUnitSphereProd_symm_apply_coe] at e
  rw [integral_subtype_comap (measurableSet_singleton _).compl F,
    restrict_compl_singleton] at e
  exact e

theorem polar_volume {F : E → G} (h : Integrable F μ) :
    (∫ x, F x ∂μ) = ∫ v : sphere (0 : E) 1,
      (∫ r : Ioi (0 : ℝ), F (r.val • v.val)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))) ∂μ.toSphere := by
  exact (polar_joint (μ := μ) F).trans (integral_prod _ ((polar_integrable_iff F).mp h))

end SphereMoments

#print axioms SphereMoments.polar_integrable_iff
#print axioms SphereMoments.polar_joint
#print axioms SphereMoments.polar_volume
