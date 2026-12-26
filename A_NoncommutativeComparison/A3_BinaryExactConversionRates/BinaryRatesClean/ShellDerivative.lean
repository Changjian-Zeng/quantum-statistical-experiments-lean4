import TiltGram
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace SphereMoments
open MeasureTheory Filter Topology Set Metric

variable {D E : Type} [Fintype D] [Nonempty D] [NormedAddCommGroup E]

theorem shell_int {f : (D → ℂ) → E} (h : ∀ z, star z ⬝ᵥ z = 1 → ContinuousAt f z) :
    Integrable f (directions D) := by
  let _ := shell_finite D
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have c : Continuous (f ∘ shellVec) := continuous_iff_continuousAt.mpr fun z =>
    (h _ (shell_one z)).comp shell_continuous.continuousAt
  have em : MeasurableEmbedding (shellVec (D := D)) :=
    shell_continuous.measurableEmbedding (fun _ _ eq => Subtype.ext (congrArg (WithLp.toLp 2) eq))
  rw [directions, integrable_smul_measure (ENNReal.inv_ne_zero.mpr (area_ne_top D))
    (ENNReal.inv_ne_top.mpr (area_ne_zero D)), em.integrable_map_iff, ← integrableOn_univ]
  exact c.continuousOn.integrableOn_compact isCompact_univ

omit [Nonempty D] in
theorem shell_range (D : Type) [Fintype D] :
    ∀ᵐ z ∂directions D, z ∈ range (shellVec (D := D)) := by
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have p := (isCompact_range (shell_continuous (D := D))).isClosed.measurableSet
  rw [ae_iff, directions, smul_apply, Measure.map_apply shell_continuous.measurable
    (show MeasurableSet {a | a ∉ range (shellVec (D := D))} from p.compl)]
  have q : (shellVec (D := D)) ⁻¹' {a | a ∉ range shellVec} = ∅ := by
    ext x
    exact iff_of_false (fun bad => bad (mem_range_self x)) (notMem_empty x)
  rw [q, measure_empty, smul_zero]

variable [NormedSpace ℝ E]

theorem shell_deriv [CompleteSpace E] {F G : ℝ → (D → ℂ) → E}
    (c : ∀ t z, star z ⬝ᵥ z = 1 → ContinuousAt (Function.uncurry F) (t,z))
    (d : ∀ t z, star z ⬝ᵥ z = 1 → ContinuousAt (Function.uncurry G) (t,z))
    (e : ∀ t z, star z ⬝ᵥ z = 1 → HasDerivAt (fun s => F s z) (G t z) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, F s z ∂directions D) (∫ z, G t z ∂directions D) t := by
  let _ := directions_prob D
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K := Icc (t - 1) (t + 1)
  have hk : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have ic : IsCompact (K ×ˢ range (shellVec (D := D))) :=
    isCompact_Icc.prod (isCompact_range shell_continuous)
  have co : ContinuousOn (Function.uncurry G) (K ×ˢ range (shellVec (D := D))) := by
    rintro ⟨s, z⟩ ⟨_, v, rfl⟩
    exact (d s _ (shell_one v)).continuousWithinAt
  obtain ⟨B, b⟩ := ic.exists_bound_of_continuousOn co
  have fi (s : ℝ) : Integrable (F s) (directions D) :=
    shell_int fun z p => (c s z p).comp (by fun_prop)
  have gi : Integrable (G t) (directions D) :=
    shell_int fun z p => (d t z p).comp (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hk
    (Eventually.of_forall fun s => (fi s).aestronglyMeasurable) (fi t) gi.aestronglyMeasurable
    ((shell_range D).mono fun z hz s hs => b (s,z) ⟨hs,hz⟩) (integrable_const B)
    ((directions_unit D).mono fun z u s _ => e s z u)).2

end SphereMoments

#print axioms SphereMoments.shell_int
#print axioms SphereMoments.shell_range
#print axioms SphereMoments.shell_deriv
