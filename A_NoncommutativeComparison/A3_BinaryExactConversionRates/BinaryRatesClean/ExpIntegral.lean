import MomentConclusion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

namespace SphereCalculus

open SphereMoments CircleLimits MeasureTheory Filter

variable {D : Type} [Fintype D] [Nonempty D]

theorem weighted_series (P f : (D → ℂ) → ℂ) (a : Continuous P) (b : Continuous f) :
    HasSum (fun n : ℕ => (∫ z, P z ^ n * f z ∂directions D) / (n.factorial : ℂ))
      (∫ z, Complex.exp (P z) * f z ∂directions D) := by
  let F (n : ℕ) (z : D → ℂ) := P z ^ n / (n.factorial : ℂ) * f z
  let M (n : ℕ) (z : D → ℂ) := ‖P z‖ ^ n / (n.factorial : ℝ) * ‖f z‖
  have fm (n : ℕ) : AEStronglyMeasurable (F n) (directions D) :=
    (((a.pow n).div_const _).mul b).aestronglyMeasurable
  have le (n : ℕ) : ∀ᵐ z ∂directions D, ‖F n z‖ ≤ M n z :=
    Eventually.of_forall fun z => by
      simp only [F, M, norm_mul, norm_div, norm_pow, Complex.norm_natCast, le_refl]
  have major (z : D → ℂ) : HasSum (fun n => M n z) (Real.exp ‖P z‖ * ‖f z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖P z‖).mul_right ‖f z‖
  have mi : Integrable (fun z => ∑' n, M n z) (directions D) := by
    simp_rw [fun z => (major z).tsum_eq]
    exact shell_int fun _ _ => (a.norm.rexp.mul b.norm).continuousAt
  have lim : ∀ᵐ z ∂directions D, HasSum (fun n => F n z) (Complex.exp (P z) * f z) :=
    Eventually.of_forall fun z => by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (P z)).mul_right (f z)
  have s := hasSum_integral_of_dominated_convergence M fm le
    (Eventually.of_forall fun z => (major z).summable) mi lim
  simpa only [F, div_mul_eq_mul_div, integral_div] using s

theorem weighted_recurrence (P f g : (D → ℂ) → ℂ)
    (a : Continuous P) (b : Continuous f) (c : Continuous g)
    (h : ∀ n : ℕ, (∫ z, P z ^ (n + 1) * f z ∂directions D) =
      ((n + 1 : ℕ) : ℂ) * (∫ z, P z ^ n * g z ∂directions D))
    (h0 : (∫ z, f z ∂directions D) = 0) :
    (∫ z, Complex.exp (P z) * f z ∂directions D) =
      ∫ z, Complex.exp (P z) * g z ∂directions D := by
  have s := (hasSum_nat_add_iff' 1).mpr (weighted_series P f a b)
  simp only [Finset.sum_range_one, pow_zero, one_mul, h0, zero_div, sub_zero] at s
  have e (n : ℕ) :
      (∫ z, P z ^ (n + 1) * f z ∂directions D) / ((n + 1).factorial : ℂ) =
        (∫ z, P z ^ n * g z ∂directions D) / (n.factorial : ℂ) := by
    have ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [h n, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ ne]
  simp_rw [e] at s
  exact s.unique (weighted_series P g a c)

end SphereCalculus

#print axioms SphereCalculus.weighted_series
#print axioms SphereCalculus.weighted_recurrence
