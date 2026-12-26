import QuantumSpectral.ExactBarycenter
import QuantumSpectral.TensorDominance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! One finite distribution matches every positive test on all blocks up to a fixed length. -/
noncomputable section
namespace QuantumSpectral
open Matrix Module ZeroInterDuality MeasureTheory
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

private theorem compact_apply {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : ℕ} (p : Fin s → K) (w : Fin s → ℝ)
    (μ : ProbabilityMeasure K) (F : K → E) (hf : Continuous F) :
    (∫ x, F x ∂(μ : Measure K)) = ∑ i, w i • F (p i) →
    ∀ L : E →L[ℝ] ℝ, (∫ x, L (F x) ∂(μ : Measure K)) = ∑ i, w i * L (F (p i)) := by
  intro he L
  have hi : Integrable F (μ : Measure K) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  refine (L.integral_comp_comm hi).trans ?_
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]

private abbrev TensorBlocks (m N : ℕ) := (j : Fin (N+1)) → Space (m^j.val)

private theorem block_dimension (m N : ℕ) :
    finrank ℝ (TensorBlocks m N) = ∑ j : Fin (N+1), 2*(m^j.val)^2 := by
  have dim : finrank ℝ ℂ = 2 := by
    rw [finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  unfold TensorBlocks
  rw [finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  change finrank ℝ (Matrix (Fin (m^j.val)) (Fin (m^j.val)) ℂ) = _
  rw [finrank_matrix,Fintype.card_fin,dim,mul_comm _ 2,pow_two]

private def block_test {m N : ℕ} (j : Fin (N+1)) (T : Space (m^j.val)) :
    TensorBlocks m N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => expectation (X j) T
    map_add' := by
      intro X Y
      simp only [Pi.add_apply, expectation, Matrix.add_mul, trace_add, Complex.add_re]
    map_smul' := by
      intro c X
      simp only [Pi.smul_apply, expectation, Matrix.smul_mul, trace_smul, Complex.smul_re,
        RingHom.id_apply] }

theorem finite_blocks {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] {m : ℕ}
    (A : K → Space m) (ha : ∀ i, (A i).PosSemidef) (ka : Continuous A)
    (μ : ProbabilityMeasure K) (N : ℕ) :
    ∃ s : ℕ, s ≤ (∑ j : Fin (N+1), 2*(m^j.val)^2) + 1 ∧
      ∃ p : Fin s → K, ∃ w : Fin s → ℝ, Prior w ∧
        ∀ n : ℕ, n ≤ N → ∀ f : Space m → ℝ, Trial m n f →
          (∫ x, f (A x) ∂(μ : Measure K)) = ∑ i, w i * f (A (p i)) := by
  let F : K → TensorBlocks m N := fun x j => matTensorPow (A x) j.val
  have hf : Continuous F := continuous_pi fun j => (word_continuous j.val).comp ka
  obtain ⟨s,hs,p,w,hw,he⟩ := atomic_barycenter μ F hf
  rw [block_dimension] at hs
  refine ⟨s,hs,p,w,hw,?_⟩
  rintro n hn f ⟨T,_,hT⟩
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  let L := block_test (m := m) j T
  have e (x : K) : f (A x) = L (F x) := hT _ (ha x)
  simp only [e]
  exact compact_apply p w μ F hf he L

end QuantumSpectral
