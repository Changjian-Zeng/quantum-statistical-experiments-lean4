import SplitConclusion
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace SphereMoments
open MeasureTheory

theorem plane_radial (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2)) =
      Real.pi * Real.Gamma (((k : ℝ) + 2) / 2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow
    (by norm_num : (1 : ℝ) ≤ 2) (show (-2 : ℝ) < k by linarith [(Nat.cast_nonneg (α := ℝ) k)])
  simpa only [Real.rpow_natCast, Real.rpow_two, show 2 * Real.pi / 2 = Real.pi by ring] using h

theorem plane_integrable (m n : ℕ) :
    Integrable (fun z : ℂ => (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^n))) volume := by
  apply (integrable_norm_iff (by fun_prop)).mp
  have g : 0 < Real.Gamma (((↑(m+n : ℕ) : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have p := Integrable.of_integral_ne_zero
    ((plane_radial (m+n)).trans_ne (mul_pos Real.pi_pos g).ne')
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_pow, norm_star, pow_add, mul_comm (Real.exp _)] using p

theorem plane_diagonal (m : ℕ) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^m))) =
      (Real.pi : ℂ) * (m.factorial : ℂ) := by
  have e (z : ℂ) : (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^m)) =
      ((‖z‖^(2*m) * Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
      Nat.mul_comm, Complex.ofReal_mul, mul_comm]
  simp_rw [e]
  rw [integral_complex_ofReal, plane_radial,
    show (((↑(2*m : ℕ) : ℝ) + 2) / 2) = m + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem plane_offdiag {m n : ℕ} (hne : m ≠ n) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^n))) = 0 := by
  let k := m + n + 1
  have hk : k ≠ 0 := by unfold k; omega
  let u := Complex.exp (2 * Real.pi * Complex.I / k)
  have root : IsPrimitiveRoot u k := Complex.isPrimitiveRoot_exp k hk
  have unit : ‖u‖ = 1 := root.norm'_eq_one hk
  let r : Circle := ⟨u, by change dist u 0 = 1; rwa [dist_zero_right]⟩
  let a := u^m * star (u^n)
  have ne : a ≠ 1 := by
    intro e
    have b : star (u^n) * u^n = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_pow, unit, one_pow, one_pow, Complex.ofReal_one]
    have eq := congrArg (fun z : ℂ => z * u^n) e
    change u^m * star (u^n) * u^n = 1 * u^n at eq
    rw [mul_assoc, b, mul_one, one_mul] at eq
    exact hne (root.pow_inj (by unfold k; omega) (by unfold k; omega) eq)
  let f := fun z : ℂ => (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^n))
  have e (z : ℂ) : f (rotation r z) = a * f z := by
    change f (u * z) = a * f z
    unfold f a
    rw [norm_mul, unit, one_mul, mul_pow, mul_pow, star_mul]
    ring
  have q := MeasureTheory.integral_comp (rotation r) f
  simp_rw [e] at q
  rw [integral_const_mul] at q
  exact (mul_eq_zero.mp (show (a - 1) * (∫ z, f z) = 0 by
    rw [sub_mul, q, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem plane_moment (m n : ℕ) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2) : ℂ) * (z^m * star (z^n))) =
      if m = n then (Real.pi : ℂ) * (m.factorial : ℂ) else 0 := by
  by_cases e : m = n
  · subst n
    rw [ite_eq_left rfl, plane_diagonal]
  · rw [ite_eq_right e, plane_offdiag e]

end SphereMoments

#print axioms SphereMoments.plane_radial
#print axioms SphereMoments.plane_integrable
#print axioms SphereMoments.plane_diagonal
#print axioms SphereMoments.plane_offdiag
#print axioms SphereMoments.plane_moment
