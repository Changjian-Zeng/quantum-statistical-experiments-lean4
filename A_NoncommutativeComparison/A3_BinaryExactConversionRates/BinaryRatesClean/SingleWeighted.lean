import OrderColumnLift

noncomputable section
namespace ArcOrder
open Matrix QCert JointGrid CircleRead CircleLimits SphereCalculus WordFixed PeakForms SlopeForms
open CongruentForms QuantumCommon BlockDiagMemory RegularBridge WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {L I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O} [Fintype L] [DecidableEq L]

def single_shift (s : L → ℝ) (b : L) (m : ℝ) (l : L) : ℝ :=
  -s b * log m + if l = b then 0 else s l * log m

theorem single_shift_order (s : L → ℝ) (b : L) (m : ℝ) (i : PhaseLabel L)
    (hq : 0 < singleOrder b s (freq i)) :
    CircleLimits.slope (freq i) (single_shift s b m) * singleOrder b s (freq i) = log m := by
  let a := -s b + ∑ l ∈ Finset.univ.erase b, s l * freq i l
  have p : 0 < a := inv_pos.mp hq
  have e : CircleLimits.slope (freq i) (single_shift s b m) = log m * a := by
    simp only [CircleLimits.slope, single_shift, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, freq_total, one_mul,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ b), ite_eq_left rfl, mul_zero, add_zero]
    unfold a
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun l h => ?_)
    rw [ite_eq_right (Finset.ne_of_mem_erase h)]
    ring
  rw [e]
  exact mul_inv_cancel_right₀ p.ne' _

omit [Fintype L] in
theorem single_shift_link (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (a : L → Fin 2) (s : L → ℝ) (b : L) {m : ℝ} (R : Matrix u.F v.F ℂ)
    (h : ∀ l, u.form (a l) (s l) * R =
      exp (-s l * log m) • (R * v.form (a l) (s l))) (l : L) :
    (show Sq u.F from (minusInput b (sample u hz a s)).val l) * R =
      exp (single_shift s b m l) •
        (R * (show Sq v.F from (minusInput b (sample v hy a s)).val l)) := by
  by_cases e : l = b
  · subst l
    rw [sample_minus_base, sample_minus_base, single_shift, ite_eq_left rfl, add_zero]
    exact h b
  have f := inv_weighted (chart_definite u hz (a l) (s l))
    (chart_definite v hy (a l) (s l)) (R := R) (z := s l * log m) (by
      rw [← neg_mul]
      exact h l)
  rw [sample_minus_other u hz a s b e, sample_minus_other v hy a s b e,
    single_shift, ite_eq_right e]
  exact weighted_sandwich (chart_definite u hz (a b) (s b))
    (chart_definite v hy (a b) (s b)) (h b) f

end ArcOrder
#print axioms ArcOrder.single_shift
#print axioms ArcOrder.single_shift_order
#print axioms ArcOrder.single_shift_link
