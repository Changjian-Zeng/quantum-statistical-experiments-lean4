import QuantumSpectral.CircleUnique
import QuantumSpectral.PhaseExampleMoments
import QuantumSpectral.ShearBoundary
import QuantumSpectral.ShearMoments
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Regular

/-! The two circle families have the same unique probability witness. -/
namespace QuantumSpectral
open MeasureTheory Set

def CircleWitness (A : Circle → Space 2) (C : Space 2) (μ : ProbabilityMeasure Circle) : Prop :=
  ∀ n : ℕ, ∀ f : Space 2 → ℝ, Trial 2 n f →
    f C ≤ ∫ x, f (A x) ∂(μ : Measure Circle)

variable {μ : ProbabilityMeasure Circle}

theorem moments_rotation (h : VanishingMoments μ) (z : Circle) :
    μ.map (z * ·) = μ := by
  refine moments_unique ?_ h
  intro n hn
  have meas : Measurable (fun x : Circle => z * x) := (continuous_const.mul continuous_id).measurable
  have coe : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  change (∫ x : Circle, (x:ℂ)^n ∂(Measure.map (fun x : Circle => z*x) (μ : Measure Circle))) = 0
  have coen : Continuous (fun x : Circle => (x : ℂ)^n) := coe.pow n
  rw [integral_map meas.aemeasurable coen.aestronglyMeasurable]
  simp only [Circle.coe_mul, mul_pow]
  rw [integral_const_mul, h n hn, mul_zero]

theorem moments_haar (h : VanishingMoments μ) :
    Measure.IsHaarMeasure (μ : Measure Circle) := by
  let _ : Measure.IsMulLeftInvariant (μ : Measure Circle) :=
    ⟨fun z => congrArg (fun ν : ProbabilityMeasure Circle => (ν : Measure Circle))
      (moments_rotation h z)⟩
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior (μ : Measure Circle) Set.univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)

theorem moments_noAtoms (h : VanishingMoments μ) :
    NoAtoms (μ : Measure Circle) := by
  refine ⟨fun s hs => ?_⟩
  let m := (μ : Measure Circle)
  have small (z : Circle) : m {z} < m s :=
    (moments_diffuse h z).trans_lt hs.pos
  choose U hu ho hl using fun z => Set.exists_isOpen_lt_of_lt {z} (m s) (small z)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun z _ => mem_iUnion.mpr ⟨z, hu z (mem_singleton z)⟩)
  have cover : s ⊆ ⋃ z ∈ (t : Set Circle), s ∩ U z := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion₂.mpr ⟨z,hz,hx,hxz⟩
  apply hs.measure_ne_zero
  refine measure_mono_null cover ((measure_biUnion_null_iff t.countable_toSet).mpr ?_)
  intro z _
  exact (hs.measure_eq_zero_or_eq (inter_subset_left (t := U z))).resolve_right
    ((measure_mono inter_subset_right).trans_lt (hl z)).ne

theorem common_circle :
    ∃ μ : ProbabilityMeasure Circle, Measure.IsHaarMeasure (μ : Measure Circle) ∧
      (∀ z : Circle, μ.map (z * ·) = μ) ∧ NoAtoms (μ : Measure Circle) ∧
      (∀ ν : ProbabilityMeasure Circle, CircleWitness phaseFamily (phaseState 0) ν ↔ ν = μ) ∧
      (∀ ν : ProbabilityMeasure Circle, CircleWitness shearFamily 1 ν ↔ ν = μ) := by
  obtain ⟨μ,p⟩ := phase_measured
  obtain ⟨ν,s⟩ := shear_separation.1
  have hp := phase_moments p
  have shearVan (w) (t : CircleWitness shearFamily 1 w) : VanishingMoments w :=
    fun k hk => (shear_moments_measure w t k).trans (zero_pow hk.ne')
  have eq := moments_unique (shearVan ν s) hp
  subst ν
  refine ⟨μ,moments_haar hp,moments_rotation hp,moments_noAtoms hp,?_,?_⟩
  · exact fun v => ⟨fun t => moments_unique (phase_moments (μ:=v) t) hp, by rintro rfl; exact p⟩
  · exact fun v => ⟨fun t => moments_unique (shearVan v t) hp, by rintro rfl; exact s⟩

end QuantumSpectral
