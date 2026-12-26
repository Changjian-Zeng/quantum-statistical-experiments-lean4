import QuantumSpectral.StrongCircleBase

/-! Transporting all tensor inequalities along the scaled phase embedding. -/
namespace QuantumSpectral
open MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem ring_transfer {r : ℝ} [MeasurableSpace (RingSpace r)] [BorelSpace (RingSpace r)]
    (ν : ProbabilityMeasure Circle) :
    RingWitness (r := r) (ν.map (ringPoint r)) ↔
      CircleWitness phaseFamily (phaseState 0) ν := by
  have test (n : ℕ) (f : Space 2 → ℝ) (hf : Trial 2 n f) :
      (f (Real.exp (r - Real.log 2) • phaseState 0) ≤
        ∫ x, f x.val ∂(Measure.map (ringPoint r) (ν : Measure Circle))) ↔
      f (phaseState 0) ≤ ∫ z, f (phaseFamily z) ∂(ν : Measure Circle) := by
    have cont : Continuous (fun x : RingSpace r => f x.val) :=
      hf.continuous continuous_subtype_val (augmented_pos equator_family r)
    have pos (z : Circle) : (phaseFamily z).PosSemidef := phase_positive z
    rw [integral_map (ring_continuous r).measurable.aemeasurable cont.aestronglyMeasurable,
      hf.exp_scale (phase_positive 0)]
    simp only [ring_value, fun z => hf.exp_scale (pos z) (r - Real.log 2)]
    rw [integral_const_mul, mul_le_mul_iff_right₀ (Real.exp_pos _)]
  exact ⟨fun h n f hf => (test n f hf).mp (h n f hf),
    fun h n f hf => (test n f hf).mpr (h n f hf)⟩

end QuantumSpectral
