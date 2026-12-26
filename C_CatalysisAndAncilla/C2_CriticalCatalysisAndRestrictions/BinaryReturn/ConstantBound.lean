import FlagCompletion

noncomputable section
namespace FlagConstant
open Real Matrix QuantumFlags FlagSlopes FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X : Matrix I I ℂ} {U V : Matrix O O ℂ} {r : ℝ}

/-- The drift at slope zero and the trace at slope minus one
bound the one-sided difference of the shifted states. -/
theorem exp_bound (h : ℝ) (p : 0 < r) :
    1 - exp (-h) ≤ r + (exp (-h) - 1 + h)/r := by
  let z := exp (-h/2)
  have c : z*z = exp (-h) := by unfold z; rw [← exp_add,show -h/2+-h/2 = -h by ring]
  have a : 1-exp (-h) ≤ 2*(1-z) := by nlinarith only [c,sq_nonneg (1-z)]
  apply a.trans
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  have d : -h/2 + 1 ≤ z := add_one_le_exp _
  nlinarith only [d,c,sq_nonneg (r-(1-z))]

theorem branch_bound (h : ℝ) (p : 0 < r) (hu : U.PosSemidef) :
    U - exp (-h) • U ≤ ((r+(exp (-h)-1+h)/r)*U.trace.re) • (1 : Matrix O O ℂ) := by
  let a := r+(exp (-h)-1+h)/r
  have b : 0 ≤ exp (-h)-1+h := by linarith only [add_one_le_exp (-h)]
  have a₀ : 0 ≤ a := add_nonneg p.le (div_nonneg b p.le)
  have u := smul_le_smul_of_nonneg_right (exp_bound h p) hu.nonneg
  rw [sub_smul,one_smul] at u
  rw [mul_smul]
  exact u.trans (smul_le_smul_of_nonneg_left (trace_bound hu le_rfl) a₀)

theorem shifted_bound (m : Instrument I O) (hx : X.PosSemidef) (tx : X.trace = 1)
    (p : 0 < r) (a : |m.moment X 0| ≤ r^2) (b : |m.moment X (-1)| ≤ r^2) :
    m.shifted X 0 - m.shifted X (-1) ≤ (3*r) • (1 : Matrix O O ℂ) := by
  let t := fun j => (m.branch X j).trace.re
  let h := m.move
  have e : (∑ j, (r+(exp (-h j)-1+h j)/r)*t j) =
      r + (m.moment X 0 - m.moment X (-1))/r := by
    have z : ∑ j, t j = 1 := m.mass X tx
    have d (j : m.J) : (r+(exp (-h j)-1+h j)/r)*t j =
        r*t j + (factor 0 (h j)*t j - factor (-1) (h j)*t j)/r := by
      simp only [factor,ite_true,neg_eq_zero,one_ne_zero,ite_false,neg_one_mul]
      ring
    simp only [d,Finset.sum_add_distrib,← Finset.mul_sum,z,mul_one,← Finset.sum_div,
      Finset.sum_sub_distrib]
    rfl
  have c : (∑ j, (r+(exp (-h j)-1+h j)/r)*t j) ≤ 3*r := by
    rw [e,← le_sub_iff_add_le',div_le_iff₀ p]
    nlinarith only [(abs_le.mp a).2,(abs_le.mp b).1]
  refine le_trans ?_ (smul_le_smul_of_nonneg_right c zero_le_one)
  simp only [Instrument.shifted,zero_mul,exp_zero,one_smul,neg_one_mul,
    ← Finset.sum_sub_distrib,Finset.sum_smul]
  exact Finset.sum_le_sum fun j _ =>
    branch_bound _ p (hx.mul_mul_conjTranspose_same (m.K j))

end FlagConstant
