import QuantumCommon.SpinNormal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace QuantumCommon

open Real Polynomial

private theorem orthogonality_off {n i : ℕ} (hne : n ≠ i) :
    (∫ t : ℝ in -π..π, Complex.exp (((n:ℂ) - i) * Complex.I * t)) = 0 := by
  have hz : ((n:ℂ) - i) * Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hz, Complex.ofReal_neg]
  have h := Complex.exp_int_mul_two_pi_mul_I ((n:ℤ) - i)
  push_cast at h
  have H : ((n:ℂ) - i) * Complex.I * π =
      ((n:ℂ) - i) * (2 * π * Complex.I) + ((n:ℂ) - i) * Complex.I * -π := by ring
  rw [H, Complex.exp_add, h, one_mul, sub_self, zero_div]

theorem phase_coefficient (p : ℝ[X]) (r : ℝ) (i : ℕ) :
    (∫ t : ℝ in -π..π,
      p.eval₂ Complex.ofRealHom (r * Complex.exp (Complex.I * t)) *
        Complex.exp (-(i:ℂ) * (Complex.I * t))) =
    ((2 * π * (p.coeff i * r^i) : ℝ) : ℂ) := by
  let N := p.natDegree + i + 1
  have hN : p.natDegree < N := by unfold N; omega
  have hi : i ∈ Finset.range N := Finset.mem_range.mpr (by unfold N; omega)
  let f (n : ℕ) (t : ℝ) := (p.coeff n:ℂ) * (r:ℂ)^n *
    Complex.exp (((n:ℂ) - i) * Complex.I * t)
  have hf (t : ℝ) :
      p.eval₂ Complex.ofRealHom (r * Complex.exp (Complex.I * t)) *
        Complex.exp (-(i:ℂ) * (Complex.I * t)) = ∑ n ∈ Finset.range N, f n t := by
    rw [eval₂_eq_sum_range' Complex.ofRealHom hN, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold f
    rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_assoc _ (Complex.exp _),
      ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hf]
  have hint (n : ℕ) (_ : n ∈ Finset.range N) :
      IntervalIntegrable (f n) MeasureTheory.volume (-π) π :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum hint, Finset.sum_eq_single_of_mem i hi]
  · simp [f, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · intro n _ hni
    unfold f
    rw [intervalIntegral.integral_const_mul, orthogonality_off hni, mul_zero]

def phaseProduct (c s r : ℝ) (h j i : ℕ) (t : ℝ) : ℂ :=
  ((c:ℂ) + s * (r * Complex.exp (Complex.I * t)))^(h-j) *
  ((s:ℂ) - c * (r * Complex.exp (Complex.I * t)))^j *
    Complex.exp (-(i:ℂ) * (Complex.I * t))

theorem phase_integral (c s r : ℝ) (h j i : ℕ) :
    (∫ t : ℝ in -π..π, phaseProduct c s r h j i t) =
      ((2 * π * (spinCoeff c s h j i * r^i) : ℝ) : ℂ) := by
  simpa only [show ∀ x : ℝ, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl, spinCoeff, spinPoly, phaseProduct, eval₂_mul, eval₂_pow, eval₂_add,
    eval₂_sub, eval₂_C, eval₂_X] using
    phase_coefficient (spinPoly c s h j) r i

end QuantumCommon
