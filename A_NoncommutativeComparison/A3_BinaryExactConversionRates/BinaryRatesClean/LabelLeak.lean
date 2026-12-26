import BridgeAudit
noncomputable section
namespace RegularBridge
open WindowBridge Real

theorem label_scalar {D : Type} [Fintype D] {a w : D → ℝ} {s : ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hl : -1 ≤ s) (ne : s ≠ 0) :
    (∑ i, w i * a i ^ (-s)) ^ (-1/s) ≤ ∑ i, w i * a i := by
  obtain ⟨j,hj,pj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, w i ≠ 0 by rw [ht]; exact one_ne_zero)
  have pp := lt_of_le_of_ne (hw j) (Ne.symm pj)
  have pos : 0 < ∑ i, w i * a i := Finset.sum_pos'
    (fun i _ => mul_nonneg (hw i) (ha i).le) ⟨j,hj,mul_pos pp (ha j)⟩
  have powp : 0 < ∑ i, w i * a i ^ (-s) := Finset.sum_pos'
    (fun i _ => mul_nonneg (hw i) (rpow_pos_of_pos (ha i) _).le)
    ⟨j,hj,mul_pos pp (rpow_pos_of_pos (ha j) _)⟩
  rw [show -1/s = (-s)⁻¹ by ring]
  rcases ne.lt_or_gt with l|l
  · apply (rpow_inv_le_iff_of_pos powp.le pos.le (neg_pos.mpr l))
      |>.mpr
    simpa only [smul_eq_mul] using
      (concaveOn_rpow (neg_pos.mpr l).le (by linarith : -s ≤ 1)).le_map_sum
        (fun i _ => hw i) ht (p := a) (fun i _ => (ha i).le)
  · have logb := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun i _ => hw i) ht
      (p := a) (fun i _ => ha i)
    have expb := convexOn_exp.map_sum_le (fun i _ => hw i) ht
      (p := fun i => log (a i)*(-s)) (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at logb expb
    simp only [← mul_assoc, ← Finset.sum_mul] at expb
    apply (rpow_le_rpow_iff_of_neg pos (rpow_pos_of_pos powp _) (neg_neg_of_pos l)).mp
    rw [rpow_inv_rpow powp.le (neg_ne_zero.mpr ne),rpow_def_of_pos pos]
    apply (exp_le_exp.mpr (mul_le_mul_of_nonpos_right logb (neg_nonpos.mpr l.le))).trans
    simpa only [fun i => rpow_def_of_pos (ha i) (-s)] using expb

theorem label_leak {D L : Type} [Fintype D] [Fintype L] {a : D → ℝ} {w : L → D → ℝ}
    {s κ : ℝ} (ha : ∀ i, 0 < a i) (hw : ∀ j i, 0 ≤ w j i)
    (ht : ∀ j, ∑ i, w j i = 1) (hl : -1 ≤ s) (ne : s ≠ 0)
    (hm : (∑ i, (∑ j, w j i) * a i) ≤ exp (-κ)) :
    (∑ j, (∑ i, w j i * a i ^ (-s)) ^ (-1/s)) ≤ exp (-κ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    label_scalar ha (hw j) (ht j) hl ne
  conv_rhs at h => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul] at h
  exact h.trans hm

end RegularBridge
#print axioms RegularBridge.label_scalar
#print axioms RegularBridge.label_leak
