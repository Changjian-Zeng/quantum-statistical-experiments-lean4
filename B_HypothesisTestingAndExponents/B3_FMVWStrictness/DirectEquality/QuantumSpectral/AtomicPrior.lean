import QuantumSpectral.Multiplicative
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A finite prior realized as a probability measure on its labels. -/
namespace QuantumSpectral
open MeasureTheory
open scoped ENNReal

theorem discrete_measure {K : Type} [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} (p : Fin n → K) (w : Fin n → ℝ)
    (hw : Prior w) : ∃ μ : ProbabilityMeasure K, ∀ f : K → ℝ, Continuous f →
      (∫ x, f x ∂(μ : Measure K)) = ∑ i, w i * f (p i) := by
  let ν (i : Fin n) : Measure K := ENNReal.ofReal (w i) • Measure.dirac (p i)
  have unit : IsProbabilityMeasure (∑ i, ν i) := by
    constructor
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [ν, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.1 i),hw.2,ENNReal.ofReal_one]
  refine ⟨⟨_,unit⟩,fun f _ => ?_⟩
  change (∫ x, f x ∂(∑ i, ν i)) = _
  have integrable (i : Fin n) : Integrable f (ν i) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _ => integrable i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ν
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 i), smul_eq_mul]

end QuantumSpectral
