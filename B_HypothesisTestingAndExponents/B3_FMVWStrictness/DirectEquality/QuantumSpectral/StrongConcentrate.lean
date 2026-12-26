import QuantumSpectral.StrongCircleBase
import QuantumSpectral.ReadoutCoord

namespace QuantumSpectral
open Set MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder

/-- At a threshold above log two, equality in the first-coordinate test
forces the entire mass of any endpoint witness onto the scaled circle. -/
theorem ring_concentrated {r : ℝ} [MeasurableSpace (RingSpace r)] [BorelSpace (RingSpace r)]
    (hr : Real.log 2 < r) (μ : ProbabilityMeasure (RingSpace r)) (hw : RingWitness μ) :
    ∀ᵐ x ∂(μ : Measure (RingSpace r)), x ∈ Set.range (ringPoint r) := by
  let _ : CompactSpace (RingSpace r) := isCompact_iff_compactSpace.mp
    (augmented_compact equator_family equator_compact r)
  let c := Real.exp (r - Real.log 2)
  have high : 1 < c := Real.one_lt_exp_iff.mpr (sub_pos.mpr hr)
  let f (X : Space 2) := (X 0 0).re
  have hf : Readout 2 1 f := readout_coord 0
  have on_circle (z : Circle) : f (ringPoint r z).val = c := by
    rw [ring_value]
    unfold f
    rw [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]
    simp [phaseFamily,phaseState,vecMulVec_apply,c]
  have low (x : RingSpace r) (hx : x ∉ range (ringPoint r)) : f x.val < c := by
    rcases x.property with h|⟨_,⟨z,rfl⟩,e⟩
    · exact ((hf.bounds h.1 h.2).2).trans_lt high
    · exact (hx ⟨z,Subtype.ext e⟩).elim
  have upper (x : RingSpace r) : f x.val ≤ c := by
    by_cases hx : x ∈ range (ringPoint r)
    · obtain ⟨z,rfl⟩ := hx
      exact (on_circle z).le
    exact (low x hx).le
  have cont : Continuous (fun x : RingSpace r => f x.val) :=
    hf.trial.continuous continuous_subtype_val (augmented_pos equator_family r)
  have integ : Integrable (fun x : RingSpace r => f x.val) (μ : Measure (RingSpace r)) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (∫ x, f x.val ∂(μ : Measure (RingSpace r))) = c := by
    refine le_antisymm ?_ ?_
    · simpa using integral_mono integ (integrable_const c) upper
    · have h := hw 1 f hf.trial
      have center : f (c • phaseState 0) = c := by
        unfold f
        rw [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]
        simp [phaseState,vecMulVec_apply]
      exact center.symm.le.trans h
  have zero : (∫ x, c - f x.val ∂(μ : Measure (RingSpace r))) = 0 := by
    rw [integral_sub (integrable_const _) integ,eq]
    simp
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (upper x))
    ((integrable_const c).sub integ)).mp zero
  filter_upwards [ae] with x hx
  by_contra hn
  exact (sub_pos.mpr (low x hn)).ne' hx

end QuantumSpectral
