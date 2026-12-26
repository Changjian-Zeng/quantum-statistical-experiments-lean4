import QuantumCommon.CommonCompare
import QuantumCommon.Weight

/-! The half-order pressure deficit is a sum of squares in the
simultaneous congruence coordinates. Faithfulness makes every column
visible, so equality at this order forces the two rows to agree. -/

namespace QuantumCommon
open Matrix QCert

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B V : QCert.Sq I} {d : I → ℝ}

theorem congruence_equal_iff (hv : IsUnit V)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    A = B ↔ ∀ i, d i = 1 := by
  constructor
  · intro h i
    have hv' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv)
    have hvh : Vᴴ * (V⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hv', Matrix.conjTranspose_one]
    have he := congrArg (fun M : QCert.Sq I => V⁻¹ * M * (V⁻¹)ᴴ) h
    simp only [ea, eb, ← Matrix.mul_assoc, hv', Matrix.one_mul] at he
    rw [hvh, Matrix.mul_assoc, hvh, Matrix.mul_one] at he
    have hi := congrArg (fun M : QCert.Sq I => (M i i).re) he.symm
    simpa using hi
  · intro h
    simp only [ea, eb, h, Complex.ofReal_one, diagonal_one, Matrix.mul_one]

private theorem exponential_half_square {x : ℝ} (hx : 0 < x) :
    (Real.exp (1/2 * Real.log x))^2 = x := by
  rw [sq, ← Real.exp_add, show 1/2 * Real.log x + 1/2 * Real.log x = Real.log x by ring,
    Real.exp_log hx]

theorem pressure_deficit (ta : A.trace = 1) (tb : B.trace = 1)
    (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    2 * (1 - pressure (colMass V) d (1/2)) =
      ∑ i, colMass V i * (1 - Real.exp (1/2 * Real.log (d i)))^2 := by
  obtain ⟨h₀,h₁⟩ := colMass_sums ta tb ea eb
  have he (i : I) :
      colMass V i * (1 - Real.exp (1/2 * Real.log (d i)))^2 =
        colMass V i + colMass V i * d i -
          2 * (colMass V i * Real.exp (1/2 * Real.log (d i))) := by
    rw [sub_sq, exponential_half_square (hd i)]
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁,
    pressure]
  ring

theorem pressure_strict (ta : A.trace = 1) (tb : B.trace = 1)
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    (hne : A ≠ B) : pressure (colMass V) d (1/2) < 1 := by
  have h : ¬ ∀ i, d i = 1 := fun he => hne ((congruence_equal_iff hv ea eb).mpr he)
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hw : 1 - Real.exp (1/2 * Real.log (d i)) ≠ 0 := by
    intro hu
    have hh := exponential_half_square (hd i)
    rw [← sub_eq_zero.mp hu, one_pow] at hh
    exact hi hh.symm
  have hp : 0 < 2 * (1 - pressure (colMass V) d (1/2)) := by
    rw [pressure_deficit ta tb hd ea eb]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (colMass_pos hv j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (colMass_pos hv i) (sq_pos_of_ne_zero hw)⟩
  linarith

end QuantumCommon
