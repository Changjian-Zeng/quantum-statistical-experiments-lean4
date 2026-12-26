import QuantumSpectral.DensityStability
import QuantumSpectral.ExactBarycenter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Preservation of the tensor moment and the error under a single finite representation. -/
namespace QuantumSpectral
open Matrix MeasureTheory ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K]

theorem atomic_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (μ : ProbabilityMeasure K)
    (F : K → E) (g : K → ℝ) (hf : Continuous F) (hg : Continuous g) :
    ∃ s : ℕ, ∃ p : Fin s → K, ∃ w : Fin s → ℝ, Prior w ∧
      (∫ x, F x ∂(μ : Measure K)) = ∑ i, w i • F (p i) ∧
      (∫ x, g x ∂(μ : Measure K)) = ∑ i, w i * g (p i) := by
  obtain ⟨s,_,p,w,hw,h⟩ := atomic_barycenter μ (fun x => (F x,g x)) (hf.prodMk hg)
  have hi : Integrable F (μ : Measure K) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hj : Integrable g (μ : Measure K) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [integral_pair hi hj] at h
  refine ⟨s,p,w,hw,?_,?_⟩
  · have e := congrArg (ContinuousLinearMap.fst ℝ E ℝ) h
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  · have e := congrArg (ContinuousLinearMap.snd ℝ E ℝ) h
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    exact e

variable {m n : ℕ} {A : K → Space m} {C : Space m} {δ : ℝ}

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [Nonempty K] in
theorem continuous_deviation (ka : Continuous A) (C : Space m) :
    Continuous (fun x => sq (A x - C)) := by
  simp_rw [frobenius_square]
  exact (ka.sub continuous_const).norm.pow 2

theorem density_measure_refined (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K)) :
    (∫ x, sq (A x-C) ∂(μ : Measure K)) ≤ δ * (1 + sq C) := by
  obtain ⟨s,p,w,hw,he,hd⟩ := atomic_pair μ (fun x => matTensorPow (A x) n)
    (fun x => sq (A x-C)) ((word_continuous n).comp ka) (continuous_deviation ka C)
  rw [hd]
  rw [he] at h
  exact density_stability_refined (A := A ∘ p) (fun i => ha _) hc (fun i => ta _) tc hw hn h

theorem density_measure (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hd : 0 ≤ δ) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K)) :
    (∫ x, sq (A x-C) ∂(μ : Measure K)) ≤ 2*δ := by
  refine (density_measure_refined μ ka ha hc ta tc hn h).trans ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [density_purity hc tc]) hd

end QuantumSpectral
