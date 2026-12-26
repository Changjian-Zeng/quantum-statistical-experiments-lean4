import QuantumCommon.OrbitCap
import QuantumCommon.OrbitTest

/-! A common nonnegative weight on the outcomes of a fixed observation. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

variable {F T J : Type} [Fintype F] [DecidableEq F] [Fintype T] [Fintype J]
    {R : T → Matrix F F ℂ} {E : J → Matrix F F ℂ} {q : J → ℝ}

/-- The same weights represent all real functions on the outcome space.
Their total mass is the weighted sum of the dimensions of the ranges. -/
theorem orbit_mass (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (he : ∀ j, (E j).IsHermitian) (hi : ∀ j, E j * E j = E j) (hq : ∀ j, 0 ≤ q j) :
    ∃ b : T → ℝ, (∀ x, 0 ≤ b x) ∧ (∑ x, b x) = (∑ j, q j * (E j).rank) ∧
      ∀ a : T → ℝ, (∑ j, q j * (successField R a * E j).trace.re) = ∑ x, a x * b x := by
  refine ⟨fun x => ∑ j, q j * (R x * E j).trace.re, ?_, ?_, ?_⟩
  · intro x
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hq j) ?_
    have hp : (E j).PosSemidef := by
      simpa only [(he j).eq, hi j] using Matrix.posSemidef_conjTranspose_mul_self (E j)
    exact (Complex.le_def.mp (positive_trace_product (hr x) hp).1).1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hs,
      Matrix.one_mul, orbit_trace_rank (he j) (hi j)]
  · intro a
    simp only [successField, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end QuantumCommon
