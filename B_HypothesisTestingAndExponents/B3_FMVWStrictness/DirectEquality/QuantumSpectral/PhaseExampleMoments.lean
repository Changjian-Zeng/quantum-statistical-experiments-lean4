import QuantumSpectral.PhaseExampleMeasure
import QuantumSpectral.CircleMoments

/-! A two-entry positive test extracts an arbitrary analytic phase moment. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality MeasureTheory
open scoped MatrixOrder ComplexOrder ComplexConjugate

private theorem word_amplitude {d : ℕ} (v u : Fin d → ℂ) :
    expectation (vecMulVec v (star v)) (vecMulVec (star u) (star (star u))) =
      ‖v ⬝ᵥ u‖^2 := by
  have e : star v ⬝ᵥ star u = conj (v ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul]
  rw [expectation, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, star_star, e,
    smul_eq_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem phase_probe (n : ℕ) (b : ℂ) :
    ∃ f : Space 2 → ℝ, Trial 2 n f ∧ ∀ z : ℂ, f (phaseState z) = ‖1 + b*z^n‖^2 := by
  let i := (tupleEquivPow 2 n).symm (fun _ => 0)
  let j := (tupleEquivPow 2 n).symm (fun _ => 1)
  let u : Fin (2^n) → ℂ := Pi.single i (1:ℂ) + Pi.single j b
  let T := vecMulVec (star u) (star (star u))
  have hi : phaseWeight n i = 0 := by simp [i, phaseWeight]
  have hj : phaseWeight n j = n := by simp [j, phaseWeight]
  refine ⟨fun Z => expectation (matTensorPow Z n) T,
    ⟨T, posSemidef_vecMulVec_self_star _, fun _ _ => rfl⟩,fun z => ?_⟩
  change expectation (matTensorPow (phaseState z) n) T = _
  rw [phase_tensor, word_amplitude]
  unfold u
  rw [dotProduct_add, dotProduct_single, dotProduct_single]
  simp only [phaseVector, hi, hj, pow_zero, mul_one, mul_comm (z^n) b]

theorem phase_moments {μ : ProbabilityMeasure Circle}
    (h : ∀ (n : ℕ) (f : Space 2 → ℝ), Trial 2 n f →
      f (phaseState 0) ≤ ∫ x, f (phaseFamily x) ∂(μ : Measure Circle)) :
    VanishingMoments μ := by
  intro n hn
  let m := (μ : Measure Circle)
  let a := ∫ x : Circle, (x:ℂ)^n ∂m
  let b := -conj a
  obtain ⟨f,hf,e⟩ := phase_probe n b
  have bound := h n f hf
  rw [e,zero_pow hn.ne',mul_zero,add_zero,norm_one,one_pow] at bound
  have expr (x : Circle) :
      f (phaseFamily x) = 1 + ‖b‖^2 + 2 * (b*(x:ℂ)^n).re := by
    rw [phaseFamily, e, Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, norm_mul, norm_pow, x.norm_coe, one_pow, mul_one,
      one_mul, Complex.conj_re]
  have coe : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  have cont : Continuous (fun x : Circle => b * (x : ℂ)^n) := continuous_const.mul (coe.pow n)
  have hi : Integrable (fun x : Circle => b * (x : ℂ)^n) m :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have line : (∫ x : Circle, (b*(x:ℂ)^n).re ∂m) = (b*a).re := by
    have re : (∫ x : Circle, (b*(x:ℂ)^n).re ∂m) =
        (∫ x : Circle, b*(x:ℂ)^n ∂m).re := integral_re hi
    rw [re, integral_const_mul]
  have realInt : Integrable (fun x : Circle => 2 * (b * (x:ℂ)^n).re) m :=
    (continuous_const.mul (Complex.continuous_re.comp cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [expr] at bound
  rw [integral_add (integrable_const _) realInt, integral_const_mul, line,
    integral_const, probReal_univ, one_smul] at bound
  have k : (b*a).re = -‖a‖^2 := by
    rw [show b = -conj a from rfl, neg_mul, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.neg_re, Complex.ofReal_re]
  have bn : ‖b‖ = ‖a‖ := by simp [b]
  rw [bn,k] at bound
  change a = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg a])

end QuantumSpectral
