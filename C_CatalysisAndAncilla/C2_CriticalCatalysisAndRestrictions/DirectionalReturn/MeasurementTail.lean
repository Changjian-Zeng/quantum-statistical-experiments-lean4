import MeasurementFidelity

noncomputable section
namespace MeasuredRadius
open Matrix Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {a l p q s t : ℝ}

theorem point_swap (l t p q : ℝ) : point l (-t) p q = point l t q p := by
  unfold point
  rw [mul_comm q p,← inv_div p q,log_inv,← abs_neg ((-t)-log (p/q))]
  congr 3
  ring_nf

theorem root_tail (hp : 0 ≤ p) (hq : 0 ≤ q) (cut : s ≤ log (p/q)) :
    sqrt (p*q) ≤ exp (-s/2)*p := by
  rcases hp.eq_or_lt with e | hp
  · rw [← e]; simp
  rcases hq.eq_or_lt with e | hq
  · rw [← e]; simp; positivity
  have w := exp_le_exp.mpr cut
  rw [exp_log (div_pos hp hq),le_div_iff₀ hq] at w
  rw [sqrt_le_iff,mul_pow,← exp_nat_mul,show (2:ℕ)*(-s/2) = -s by push_cast; ring,exp_neg]
  exact ⟨by positivity,(le_inv_mul_iff₀ (exp_pos s)).mpr (by nlinarith [mul_le_mul_of_nonneg_left w hp.le])⟩

theorem point_center (hl : 0 ≤ l) (_ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    exp (-l*a)*(sqrt (p*q)-exp (-a/2)*(p+q)) ≤ point l 0 p q := by
  by_cases e : |log (p/q)| ≤ a
  · rw [point,zero_sub,abs_neg,mul_comm (sqrt _)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hl)))
        (sqrt_nonneg _))
  have small : sqrt (p*q) ≤ exp (-a/2)*(p+q) := by
    rcases lt_abs.mp (lt_of_not_ge e) with h|h
    · exact (root_tail hp hq h.le).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hq) (exp_pos _).le)
    rw [← log_inv,inv_div] at h
    rw [mul_comm p q]
    exact (root_tail hq hp h.le).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hp) (exp_pos _).le)
  exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr small)).trans
    (point_nonneg _ _ _ _)

theorem point_right (hl : 0 ≤ l) (hst : s ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    point l t p q ≤ exp (-l*(t-s))*point l s p q + exp (-s/2)*p := by
  rcases le_total (log (p/q)) s with e|e
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [point,point,abs_of_nonneg (sub_nonneg.mpr (e.trans hst)),abs_of_nonneg (sub_nonneg.mpr e),
      mul_left_comm (exp _) (sqrt _),← exp_add]
    exact le_of_eq (by congr 2; ring)
  refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (point_nonneg _ _ _ _))
    (le_trans ?_ (root_tail hp hq e))
  exact mul_le_of_le_one_right (sqrt_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _)))

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℂ}

theorem G_swap (l t : ℝ) (P Q : Matrix I I ℂ) : G l (-t) P Q = G l t Q P := by
  unfold G score
  simp_rw [point_swap]

theorem G_zero (hl : 0 ≤ l) (ha : 0 ≤ a) (hp : IsQuantumState P) (hq : IsQuantumState Q) :
    exp (-l*a)*(rootFidelity P Q - 2*exp (-a/2)) ≤ G l 0 P Q := by
  refine le_ciInf fun M => ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    point_center hl ha (M.real hp.1 j).2 (M.real hq.1 j).2
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    M.total hp,M.total hq,one_add_one_eq_two,mul_comm (exp (-a/2))] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (measured_fidelity M hp.1 hq.1) (le_refl _))
    (exp_pos _).le).trans h

theorem G_right (hl : 0 ≤ l) (_hs : 0 ≤ s) (hst : s ≤ t) (hp : IsQuantumState P)
    (hq : IsQuantumState Q) :
    G l t P Q ≤ exp (-l*(t-s))*G l s P Q + exp (-s/2) := by
  rw [← sub_le_iff_le_add,mul_comm,← div_le_iff₀ (exp_pos _)]
  refine le_ciInf fun M => ?_
  rw [div_le_iff₀ (exp_pos _),mul_comm,sub_le_iff_le_add]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    point_right hl hst (M.real hp.1 j).2 (M.real hq.1 j).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,M.total hp,mul_one] at h
  exact (G_le_score _ _ _ _ M).trans h

theorem G_left (hl : 0 ≤ l) (hs : 0 ≤ s) (hst : s ≤ t) (hp : IsQuantumState P)
    (hq : IsQuantumState Q) :
    G l (-t) P Q ≤ exp (-l*(t-s))*G l (-s) P Q + exp (-s/2) := by
  rw [G_swap,G_swap]
  exact G_right hl hs hst hq hp

end MeasuredRadius

#print axioms MeasuredRadius.point_swap
#print axioms MeasuredRadius.root_tail
#print axioms MeasuredRadius.point_center
#print axioms MeasuredRadius.point_right
#print axioms MeasuredRadius.G_swap
#print axioms MeasuredRadius.G_zero
#print axioms MeasuredRadius.G_right
#print axioms MeasuredRadius.G_left
