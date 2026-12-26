import QuantumSpectral.StrongSeparation
import QuantumSpectral.StrongPush
import QuantumSpectral.StrongRingTransfer
import QuantumSpectral.StrongConcentrate

namespace QuantumSpectral
open MeasureTheory ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

/-- Above the transition the optimal common measure is unique even when
arbitrary normalized density matrices are permitted as additional labels. -/
theorem unique_ring_prior {r : ℝ} [MeasurableSpace (RingSpace r)] [BorelSpace (RingSpace r)]
    (hr : Real.log 2 < r) :
    ∃ ν : ProbabilityMeasure Circle,
      Measure.IsHaarMeasure (ν : Measure Circle) ∧
      NoAtoms ((ν.map (ringPoint r)) : Measure (RingSpace r)) ∧
      ∀ μ : ProbabilityMeasure (RingSpace r),
        RingWitness μ ↔ μ = ν.map (ringPoint r) := by
  obtain ⟨ν,haar,_,diffuse,unique,_⟩ := common_circle
  refine ⟨ν,haar,ring_diffuse diffuse,fun μ => ?_⟩
  constructor
  · intro h
    obtain ⟨τ,rfl⟩ := ring_lift μ (ring_concentrated hr μ h)
    rw [(unique τ).mp ((ring_transfer (r := r) τ).mp h)]
  · rintro rfl
    exact (ring_transfer (r := r) ν).mpr ((unique ν).mpr rfl)

/-- At each finite cutoff the smallest list has exactly one more label
than the cutoff. Across all lengths the operator witness is uniquely
the image of normalized Haar measure. -/
theorem equator_rigidity {r : ℝ} (hr : Real.log 2 < r) :
    let K := RingSpace r
    let _ : MeasurableSpace K := borel _
    strongRate {phaseState 0} equator r = r-Real.log 2 ∧
    (∀ N, IsLeast (prefixSizes r N) (N+1)) ∧
    ∃ ν : ProbabilityMeasure Circle,
       Measure.IsHaarMeasure (ν : Measure Circle) ∧
       NoAtoms ((ν.map (ringPoint r)) : Measure K) ∧
       ∀ μ : ProbabilityMeasure K,
         (∀ n : ℕ, matTensorPow (Real.exp (r-Real.log 2) • phaseState 0) n ≤
           ∫ x, matTensorPow x.val n ∂(μ : Measure K)) ↔ μ = ν.map (ringPoint r) := by
  let K := RingSpace r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (augmented_compact equator_family equator_compact r)
  let _ : Nonempty K := ⟨ringPoint r 1⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨ν,haar,hn,uniq⟩ := unique_ring_prior hr
  refine ⟨(equator_rate r).trans (max_eq_right (sub_nonneg.mpr hr.le)),prefix_minimum hr,
    ν,haar,hn,fun μ => ?_⟩
  exact (operator_measure_iff (A := fun x : K => x.val) continuous_subtype_val
    (augmented_pos equator_family r)
    ((phase_positive 0).smul (Real.exp_pos (r-Real.log 2)).le) μ).symm.trans (uniq μ)

end QuantumSpectral
