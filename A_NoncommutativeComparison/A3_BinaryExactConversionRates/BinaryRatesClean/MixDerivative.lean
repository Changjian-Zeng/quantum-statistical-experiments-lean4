import ShearData

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory Filter Topology Set Metric
set_option maxHeartbeats 1200000

def mixShell (D : Type) [Fintype D] : Set ((Unit → ℂ) × (D → ℂ)) :=
  range (shellVec (D := Unit)) ×ˢ range (shellVec (D := D))

theorem mix_compact (D : Type) [Fintype D] : IsCompact (mixShell D) := by
  let _ : CompactSpace (Shell Unit) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (isCompact_range shell_continuous).prod (isCompact_range shell_continuous)

theorem mix_prob (D : Type) [Fintype D] [Nonempty D] : IsProbabilityMeasure (mixMeasure D) := by
  let _ := directions_prob Unit
  let _ := directions_prob D
  unfold mixMeasure
  infer_instance

theorem mix_range (D : Type) [Fintype D] [Nonempty D] :
    ∀ᵐ p ∂mixMeasure D, p ∈ mixShell D := by
  let _ := directions_prob D
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (mix_compact D).isClosed.measurableSet).mpr
    ((shell_range Unit).mono fun _ hw => (shell_range D).mono fun _ hz => ⟨hw, hz⟩)

theorem mix_unit (D : Type) [Fintype D] [Nonempty D] :
    ∀ᵐ p ∂mixMeasure D, star p.1 ⬝ᵥ p.1 = 1 ∧ star p.2 ⬝ᵥ p.2 = 1 := by
  filter_upwards [mix_range D] with p h
  obtain ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ := h
  rw [← hw, ← hz]
  exact ⟨shell_one w, shell_one z⟩

variable {D : Type} [Fintype D] [Nonempty D]

theorem mix_int {f : (Unit → ℂ) × (D → ℂ) → ℝ}
    (h : ∀ w z, star w ⬝ᵥ w = 1 → star z ⬝ᵥ z = 1 → ContinuousAt f (w, z)) :
    Integrable f (mixMeasure D) := by
  let _ := mix_prob D
  have c : ContinuousOn f (mixShell D) := by
    rintro ⟨w,z⟩ ⟨⟨u,rfl⟩, ⟨v,rfl⟩⟩
    exact (h _ _ (shell_one u) (shell_one v)).continuousWithinAt
  have i := c.integrableOn_compact (μ := mixMeasure D) (mix_compact D)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mix_range D)] at i

theorem mix_deriv {F G : ℝ → (Unit → ℂ) × (D → ℂ) → ℝ}
    (c : ∀ t w z, star w ⬝ᵥ w = 1 → star z ⬝ᵥ z = 1 →
      ContinuousAt (Function.uncurry F) (t,w,z))
    (d : ∀ t w z, star w ⬝ᵥ w = 1 → star z ⬝ᵥ z = 1 →
      ContinuousAt (Function.uncurry G) (t,w,z))
    (e : ∀ t w z, star w ⬝ᵥ w = 1 → star z ⬝ᵥ z = 1 →
      HasDerivAt (fun s => F s (w,z)) (G t (w,z)) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ p, F s p ∂mixMeasure D) (∫ p, G t p ∂mixMeasure D) t := by
  let _ := mix_prob D
  let K := Icc (t - 1) (t + 1)
  have hk : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have ic : IsCompact (K ×ˢ mixShell D) := isCompact_Icc.prod (mix_compact D)
  have co : ContinuousOn (Function.uncurry G) (K ×ˢ mixShell D) := by
    rintro ⟨s,w,z⟩ ⟨_, ⟨u,rfl⟩, ⟨v,rfl⟩⟩
    exact (d s _ _ (shell_one u) (shell_one v)).continuousWithinAt
  obtain ⟨B, b⟩ := ic.exists_bound_of_continuousOn co
  have fi (s : ℝ) : Integrable (F s) (mixMeasure D) :=
    mix_int fun w z hw hz => (c s w z hw hz).comp (by fun_prop)
  have gi : Integrable (G t) (mixMeasure D) :=
    mix_int fun w z hw hz => (d t w z hw hz).comp (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hk
    (Eventually.of_forall fun s => (fi s).aestronglyMeasurable) (fi t) gi.aestronglyMeasurable
    ((mix_range D).mono fun p hp s hs => b (s,p) ⟨hs,hp⟩) (integrable_const B)
    ((mix_unit D).mono fun p hp s _ => e s p.1 p.2 hp.1 hp.2)).2

end SphereCalculus

#print axioms SphereCalculus.mixShell
#print axioms SphereCalculus.mix_compact
#print axioms SphereCalculus.mix_prob
#print axioms SphereCalculus.mix_range
#print axioms SphereCalculus.mix_unit
#print axioms SphereCalculus.mix_int
#print axioms SphereCalculus.mix_deriv
