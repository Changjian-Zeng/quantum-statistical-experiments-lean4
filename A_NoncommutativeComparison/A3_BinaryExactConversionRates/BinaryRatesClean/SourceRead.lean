import BridgeAudit
noncomputable section
namespace RegularBridge
open WindowBridge Real

theorem source_zero {D : Type} [Fintype D] {a : D → ℝ} {s : ℝ}
    (ha : ∀ i, a i = 0) (hu : s < 1) :
    let p := (1-s)⁻¹
    (∑ i, a i ^ p) ^ ((1:ℝ)/p) = 0 ∧ (∑ i, a i) = 0 := by
  have hp : 0 < (1-s)⁻¹ := inv_pos.mpr (sub_pos.mpr hu)
  simp [ha,zero_rpow hp.ne',zero_rpow (sub_pos.mpr hu).ne']

theorem source_read {D : Type} [Fintype D] {a : D → ℝ} {s : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : s < 1) (ne : s ≠ 0) :
    let p := (1-s)⁻¹
    let R := (∑ i, a i ^ p) ^ ((1:ℝ)/p)
    (0 < s → R ≤ ∑ i, a i) ∧ (s < 0 → (∑ i, a i) ≤ R) := by
  let p := (1-s)⁻¹
  let S := ∑ i, a i
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hu)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => ha i)
  have hP : 0 ≤ ∑ i, a i ^ p := Finset.sum_nonneg (fun i _ => rpow_nonneg (ha i) p)
  have leS (i : D) : a i ≤ S := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  have fac (x : ℝ) : x ^ p = x ^ (p-1) * x := by
    by_cases z : x = 0
    · simp [z,zero_rpow hp.ne']
    rw [← rpow_add_one z,sub_add_cancel]
  have add : S ^ p = ∑ i, S^(p-1)*a i := by rw [fac S,← Finset.mul_sum]
  change (0 < s → (∑ i, a i ^ p) ^ ((1:ℝ)/p) ≤ S) ∧
    (s < 0 → S ≤ (∑ i, a i ^ p) ^ ((1:ℝ)/p))
  rw [one_div,rpow_inv_le_iff_of_pos hP hS hp,le_rpow_inv_iff_of_pos hS hP hp,add]
  rcases ne.lt_or_gt with l|l
  · refine ⟨fun bad => (l.not_ge bad.le).elim,fun _ => Finset.sum_le_sum ?_⟩
    intro i _
    rw [fac (a i)]
    rcases (ha i).eq_or_lt with z|z
    · rw [← z,mul_zero,mul_zero]
    have lp : p < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1 < 1-s)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos z (leS i)
      (sub_nonpos.mpr lp.le)) z.le
  · refine ⟨fun _ => Finset.sum_le_sum ?_,fun bad => (l.not_ge bad.le).elim⟩
    intro i _
    rw [fac (a i)]
    have lp : 1 < p := (one_lt_inv₀ (sub_pos.mpr hu)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (ha i) (leS i)
      (sub_nonneg.mpr lp.le)) (ha i)

end RegularBridge
#print axioms RegularBridge.source_zero
#print axioms RegularBridge.source_read
