import QuantumSpectral.CompactTrials

namespace QuantumSpectral
open Matrix ZeroInterDuality MeasureTheory
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

private noncomputable def pair_functional {d : ℕ} (T : Space d) : Space d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => expectation X T
    map_add' := by
      intro X Y
      simp only [expectation, Matrix.add_mul, trace_add, Complex.add_re]
    map_smul' := by
      intro c X
      simp only [expectation, Matrix.smul_mul, trace_smul, Complex.smul_re, RingHom.id_apply] }

private theorem compact_integral_pair {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : ProbabilityMeasure K) (F : K → E)
    (hF : Continuous F) (L : E →L[ℝ] ℝ) :
    (∫ x, L (F x) ∂(μ : Measure K)) = L (∫ x, F x ∂(μ : Measure K)) := by
  have hi : Integrable F (μ : Measure K) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  exact L.integral_comp_comm hi

variable {m : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] {A : K → Space m} {C : Space m}

/-- For a fixed measure, scalar testing and matrix domination are equivalent
at each block length. -/
theorem operator_block_iff (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (μ : ProbabilityMeasure K) (n : ℕ) :
    (∀ f : Space m → ℝ, Trial m n f → f C ≤ ∫ x, f (A x) ∂(μ : Measure K)) ↔
      matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K) := by
  let F (x : K) := matTensorPow (A x) n
  have hF : Continuous F := (word_continuous n).comp ka
  have hp : (∫ x, F x ∂(μ : Measure K)).PosSemidef := by
    obtain ⟨s,_,p,w,hw,eq⟩ := atomic_barycenter μ F hF
    rw [eq]
    exact sum_psd _ fun i => (tensor_positive (ha (p i)) n).smul (hw.1 i)
  have pair (T : Space (m^n)) :
      (∫ x, expectation (F x) T ∂(μ : Measure K)) =
        expectation (∫ x, F x ∂(μ : Measure K)) T :=
    compact_integral_pair μ F hF (pair_functional T)
  rw [test_order (tensor_positive hc n) hp]
  constructor
  · intro h T hT
    exact (h (fun Z => expectation (matTensorPow Z n) T) ⟨T,hT,fun _ _ => rfl⟩).trans_eq
      (pair T)
  · rintro h f ⟨T,hT,eq⟩
    have e (x : K) : f (A x) = expectation (F x) T := eq _ (ha x)
    simp only [e, eq C hc, pair]
    exact h T hT

theorem operator_measure_iff (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (μ : ProbabilityMeasure K) :
    (∀ n : ℕ, ∀ f : Space m → ℝ, Trial m n f → f C ≤ ∫ x, f (A x) ∂(μ : Measure K)) ↔
      ∀ n : ℕ, matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K) :=
  forall_congr' (operator_block_iff ka ha hc μ)

/-- One probability measure dominates all tensor powers simultaneously. -/
theorem measured_operator (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) :
    Measured A C ↔ ∃ μ : ProbabilityMeasure K, ∀ n : ℕ,
      matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K) :=
  exists_congr (operator_measure_iff ka ha hc)

end QuantumSpectral
