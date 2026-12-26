import QuantumSpectral.ShearLower
import QuantumSpectral.BlockCubature
import QuantumSpectral.DominanceOrder
import Mathlib.MeasureTheory.Group.Circle

/-! A common prior for all shear blocks has every analytic moment fixed. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality MeasureTheory
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

private theorem shear_apply {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : ProbabilityMeasure Circle) {F : Circle → E} (hf : Continuous F)
    {s : ℕ} (p : Fin s → Circle) (w : Fin s → ℝ)
    (avg : (∫ x, F x ∂(μ : Measure Circle)) = ∑ i, w i • F (p i))
    (L : E →L[ℝ] G) :
    (∫ x, L (F x) ∂(μ : Measure Circle)) = ∑ i, w i • L (F (p i)) := by
  have hi : Integrable F (μ : Measure Circle) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  refine (L.integral_comp_comm hi).trans ?_
  rw [avg, map_sum]
  simp only [map_smul]

private def shearTest {m : ℕ} (T : Space m) : (Space m × ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => expectation X.1 T
    map_add' := by
      intro X Y
      simp only [Prod.fst_add, expectation, Matrix.add_mul, trace_add, Complex.add_re]
    map_smul' := by
      intro c X
      simp only [Prod.smul_fst, expectation, Matrix.smul_mul, trace_smul, Complex.smul_re,
        RingHom.id_apply] }

theorem shear_moments_measure (μ : ProbabilityMeasure Circle)
    (h : ∀ n : ℕ, ∀ f : Space 2 → ℝ, Trial 2 n f →
      f 1 ≤ ∫ x, f (shearFamily x) ∂(μ : Measure Circle)) (n : ℕ) :
    (∫ x : Circle, (x:ℂ)^n ∂(μ : Measure Circle)) = (0:ℂ)^n := by
  let F (x : Circle) := (matTensorPow (shearFamily x) n, (x:ℂ)^n)
  have hf : Continuous F :=
    ((word_continuous n).comp shear_continuous).prodMk (continuous_subtype_val.pow n)
  obtain ⟨s, _, p, w, hw, avg⟩ := atomic_barycenter μ F hf
  have dom : MixedDom (shearFamily ∘ p) (1 : Space 2) n w := by
    apply (mixed_iff_trials (fun i => (shear_positive (p i)).posSemidef)
      PosSemidef.one hw.1).mpr
    intro f trial
    refine (h n f trial).trans_eq ?_
    obtain ⟨T, _, eq⟩ := trial
    let L := shearTest T
    have e (x : Circle) : f (shearFamily x) = L (F x) :=
      eq _ (shear_positive x).posSemidef
    simp only [e]
    exact shear_apply μ hf p w avg L
  let P : (Space (2^n) × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ _ _
  change (∫ x : Circle, P (F x) ∂(μ : Measure Circle)) = _
  exact (shear_apply μ hf p w avg P).trans (shear_moments p w hw dom n le_rfl)

end QuantumSpectral
