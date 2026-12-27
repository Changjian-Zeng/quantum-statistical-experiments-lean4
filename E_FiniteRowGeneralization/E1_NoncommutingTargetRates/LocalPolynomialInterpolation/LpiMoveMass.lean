import LpiSeries

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {σ : Type}
local notation "Pol" => MvPolynomial σ ℂ

theorem mass_nat (k : ℕ) (p : Pol) : Mass (Scale 1) (k • p) ≤ k * Mass (Scale 1) p := by
  have e : k • p = C (k:ℂ) * p := by rw [map_natCast,nsmul_eq_mul]
  rw [e]
  refine (mass_product (scale_nn zero_le_one) (scale_mul 1) _ _).trans ?_
  simp only [mass_const,Complex.norm_natCast,le_refl]

theorem mass_move (t : Pol) (g : ℕ → Pol) {M : ℝ}
    (hg : ∀ i, Mass (Scale 1) (g i) ≤ M) (n : ℕ) :
    Mass (Scale 1) (SeriesMove t g n) ≤ (1+Mass (Scale 1) t)^n * M := by
  rw [add_pow,Finset.sum_mul]
  refine (mass_sum (scale_nn zero_le_one) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [one_pow,one_mul]
  refine (mass_nat _ _).trans ?_
  rw [mul_comm ((Mass (Scale 1) t)^(n-i)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mass_product (scale_nn zero_le_one) (scale_mul 1) _ _).trans ?_
  exact mul_le_mul (mass_pow zero_le_one _ _) (hg i) (mass_nonneg (scale_nn zero_le_one) _)
    (pow_nonneg (mass_nonneg (scale_nn zero_le_one) t) _)

theorem move_tail (I : Ideal Pol) (t : Pol) (ht : t ∈ I) (g : ℕ → Pol)
    (b l n : ℕ) (hg : ∀ i, b < i → g i = 0) (h : b+l ≤ n) :
    SeriesMove t g n ∈ I^l := by
  apply Ideal.sum_mem
  intro i hi
  by_cases e : b < i
  · simp [hg i e]
  exact (I^l).nsmul_mem (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right
    (show l ≤ n-i by omega) (Ideal.pow_mem_pow ht _))) _


end LocalPolynomialInterpolation
