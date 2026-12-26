import PhaseVolume
import PowerMoment

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

theorem power_orthogonal (a b : D → ℕ) (h : ∑ j, a j ≠ ∑ j, b j) :
    (∫ z, powerPair a b z ∂directions D) = 0 := by
  let m := ∑ i, a i
  let n := ∑ i, b i
  let k := m+n+1
  have hk : k ≠ 0 := by unfold k; omega
  let c := Complex.exp (2 * Real.pi * Complex.I / k)
  have r : IsPrimitiveRoot c k := Complex.isPrimitiveRoot_exp k hk
  have e := r.norm'_eq_one hk
  have q : c^m * star (c^n) ≠ 1 := by
    intro l
    have u := congrArg (fun z => z * c^n) l
    have t : star (c^n) * c^n = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, e,
        one_pow, one_pow, Complex.ofReal_one]
    simp only [mul_assoc, t, mul_one, one_mul] at u
    exact h (r.pow_inj (by unfold k; omega) (by unfold k; omega) u)
  have eq (z : D → ℂ) : powerPair a b (c • z) =
      c^m * star (c^n) * powerPair a b z := by
    simp only [powerPair, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum, star_mul, m, n]
    ring
  have hc : Continuous (powerPair a b) := by unfold powerPair; fun_prop
  have t := phase_complex e hc
  simp_rw [eq] at t
  rw [integral_const_mul] at t
  exact (mul_eq_zero.mp (show (c^m * star (c^n)-1) * (∫ z, powerPair a b z ∂directions D) = 0
    by rw [sub_mul, t, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr q)

end SphereCalculus
#print axioms SphereCalculus.power_orthogonal
