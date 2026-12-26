import MixDerivative
import AngleMean

noncomputable section
namespace SphereCalculus
open Matrix MeasureTheory SphereMoments Filter Topology Set

theorem shift_average (f : (Unit → ℂ) → (Unit → ℂ) → ℝ)
    (c : Continuous (Function.uncurry f)) (n : ℕ) :
    (∫ u : Unit → ℂ, (∫ w : Unit → ℂ, f w ((w () ^ n) • u) ∂directions Unit)
      ∂directions Unit) =
    ∫ w : Unit → ℂ, (∫ u : Unit → ℂ, f w u ∂directions Unit) ∂directions Unit := by
  let _ := directions_prob Unit
  let g := fun u w : Unit → ℂ => f w ((w () ^ n) • u)
  have d : Continuous (Function.uncurry g) :=
    c.comp (show Continuous (fun p : (Unit → ℂ) × (Unit → ℂ) =>
      (p.2, (p.2 () ^ n) • p.1)) by fun_prop)
  have h : Integrable (Function.uncurry g) (mixMeasure Unit) :=
    mix_int fun _ _ _ _ => d.continuousAt
  refine (integral_integral_swap (f := g) h).trans (integral_congr_ae ?_)
  filter_upwards [directions_unit Unit] with w u
  have e : ‖w () ^ n‖ = 1 := by
    have l : ‖w ()‖ = 1 := by nlinarith [phase_norm_sq u, norm_nonneg (w ())]
    rw [norm_pow, l, one_pow]
  have q : Continuous (f w) :=
    c.comp (show Continuous (fun v : Unit → ℂ => (w,v)) by fun_prop)
  exact phase_real e q

theorem continuous_avg (f : (Unit → ℂ) → (Unit → ℂ) → ℝ)
    (c : Continuous (Function.uncurry f)) :
    Continuous (fun w => ∫ u, f w u ∂directions Unit) := by
  let _ := directions_prob Unit
  let _ : CompactSpace (Shell Unit) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : IsCompact (range (shellVec (D := Unit))) := isCompact_range shell_continuous
  rw [continuous_iff_continuousAt]
  intro w
  obtain ⟨K, hk, h⟩ := exists_compact_mem_nhds w
  obtain ⟨B, b⟩ := (hk.prod hc).exists_bound_of_continuousOn c.continuousOn
  have q (v : Unit → ℂ) : Continuous (f v) :=
    c.comp (show Continuous (fun u : Unit → ℂ => (v,u)) by fun_prop)
  have r (u : Unit → ℂ) : Continuous (fun v => f v u) :=
    c.comp (show Continuous (fun v : Unit → ℂ => (v,u)) by fun_prop)
  refine continuousAt_of_dominated (F := f)
    (Eventually.of_forall fun v => (q v).aestronglyMeasurable) ?_ (integrable_const B)
    (Eventually.of_forall fun u => (r u).continuousAt)
  filter_upwards [h] with v hv
  exact (shell_range Unit).mono fun u hu => b (v,u) ⟨hv,hu⟩

end SphereCalculus

#print axioms SphereCalculus.shift_average
#print axioms SphereCalculus.continuous_avg
