import ShiftLower
import ShiftLimit

noncomputable section
namespace SphereCalculus
open Matrix MeasureTheory SphereMoments Filter Topology Set

variable {I : Type*} [Fintype I]

theorem shift_family (F : (Unit → ℂ) → (I → ℂ) → ℝ)
    (c : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (fun (w : Unit → ℂ) (r : I → ℝ) =>
      ∫ u : Unit → ℂ, F w (fun i => (r i : ℂ) * u ()) ∂directions Unit)) := by
  let _ := directions_prob Unit
  let _ : CompactSpace (Shell Unit) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : IsCompact (range (shellVec (D := Unit))) := isCompact_range shell_continuous
  let f := fun (p : (Unit → ℂ) × (I → ℝ)) (u : Unit → ℂ) =>
    F p.1 (fun i => (p.2 i : ℂ) * u ())
  have cf : Continuous (Function.uncurry f) :=
    c.comp (show Continuous (fun a : ((Unit → ℂ) × (I → ℝ)) × (Unit → ℂ) =>
      (a.1.1, fun i => (a.1.2 i : ℂ) * a.2 ())) by fun_prop)
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K, hk, h⟩ := exists_compact_mem_nhds p
  obtain ⟨B, b⟩ := (hk.prod hc).exists_bound_of_continuousOn cf.continuousOn
  have q (v) : Continuous (f v) :=
    cf.comp (show Continuous (fun u : Unit → ℂ => (v,u)) by fun_prop)
  have r (u : Unit → ℂ) : Continuous (fun v => f v u) :=
    cf.comp (show Continuous (fun v : (Unit → ℂ) × (I → ℝ) => (v,u)) by fun_prop)
  refine continuousAt_of_dominated (F := f)
    (Eventually.of_forall fun v => (q v).aestronglyMeasurable) ?_ (integrable_const B)
    (Eventually.of_forall fun u => (r u).continuousAt)
  filter_upwards [h] with v hv
  exact (shell_range Unit).mono fun u hu => b (v,u) ⟨hv,hu⟩

theorem shift_minimum [DecidableEq I] [Nonempty I]
    (F : (Unit → ℂ) → (I → ℂ) → ℝ) (c : Continuous (Function.uncurry F)) (a : ℝ)
    (l : ∀ P : I → Polynomial ℂ, (∀ i, (P i).eval 0 = 0) →
      ∀ u : Unit → ℂ, a ≤ ∫ w : Unit → ℂ, F w (fun i => (P i).eval (w ()) * u ())
        ∂directions Unit) :
    a ≤ ∫ w : Unit → ℂ, Finset.univ.inf' Finset.univ_nonempty
      (fun i : I => ∫ u : Unit → ℂ, F w (fun j => if j = i then u () else 0)
        ∂directions Unit) ∂directions Unit := by
  have h := shift_limit _ (shift_family F c) a (shift_lower F c a l)
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul] using h

end SphereCalculus

#print axioms SphereCalculus.shift_family
#print axioms SphereCalculus.shift_minimum
