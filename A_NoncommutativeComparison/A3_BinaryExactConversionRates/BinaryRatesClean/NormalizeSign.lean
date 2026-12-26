import SlopeSum

noncomputable section
namespace SingleSign
open JointGrid
set_option maxHeartbeats 1600000

variable {L : Type} [Fintype L] [DecidableEq L] {w p : L → ℝ}

omit [Fintype L] [DecidableEq L] in
theorem ratio_lower (hw : OpenPowers w) (hp : ∀ i, 0 ≤ p i)
    (i : L) (hoff : w i < 0 → p i = 0) : p i ≤ p i / w i := by
  rcases lt_or_gt_of_ne (hw i).2.2 with h|h
  · rw [hoff h, zero_div]
  · exact (le_div_iff₀ h).mpr (mul_le_of_le_one_right (hp i) (hw i).2.1.le)

theorem normalized_negative (hw : OpenPowers w) (hp : ∀ i, 0 ≤ p i)
    {j : L} (hj : w j < 0) (pj : 0 < p j)
    (hsingle : ∀ i, i ≠ j → w i < 0 → p i = 0)
    (hsum : (∑ i, p i / w i) ≤ 0) :
    let D := p j / (-w j)
    0 < D ∧ ∃ q : L → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      (∀ i, i ≠ j → q i = (p i / w i) / D) ∧
      q j = 1 - ∑ i ∈ Finset.univ.erase j, q i := by
  intro D
  have hd : 0 < D := div_pos pj (neg_pos.mpr hj)
  let a := fun i => (p i / w i) / D
  let T := Finset.univ.erase j
  have bound : ∑ i ∈ T, a i ≤ 1 := by
    unfold a
    rw [← Finset.sum_div]
    apply (div_le_one hd).mpr
    have e : (∑ i ∈ T, p i / w i) + p j / w j = ∑ i, p i / w i :=
      Finset.sum_erase_add _ (fun i => p i / w i) (Finset.mem_univ j)
    have sign : D = -(p j / w j) := div_neg _
    linarith
  let q := fun i => if i = j then 1 - ∑ k ∈ T, a k else a i
  have other (i : L) (hi : i ≠ j) : q i = a i := by simp [q, hi]
  have same : ∑ i ∈ T, q i = ∑ i ∈ T, a i :=
    Finset.sum_congr rfl fun i hi => other i (Finset.ne_of_mem_erase hi)
  have last : q j = 1 - ∑ i ∈ T, q i := by rw [same]; simp [q]
  refine ⟨hd, q, ?_, ?_, other, last⟩
  · intro i
    by_cases e : i = j
    · rw [e, last, same]
      exact sub_nonneg.mpr bound
    rw [other i e]
    exact div_nonneg ((hp i).trans (ratio_lower hw hp i (hsingle i e))) hd.le
  · rw [← Finset.sum_erase_add _ q (Finset.mem_univ j), last]
    exact add_sub_cancel _ _

omit [DecidableEq L] in
theorem normalized_positive (hw : OpenPowers w) (hp : ∀ i, 0 ≤ p i)
    (hoff : ∀ i, w i < 0 → p i = 0) (hsum : ∑ i, p i = 1) :
    let D := ∑ i, p i / w i
    1 ≤ D ∧ (∀ i, 0 ≤ (p i / w i) / D) ∧ ∑ i, (p i / w i) / D = 1 := by
  intro D
  have lower (i : L) := ratio_lower hw hp i (hoff i)
  have hd : 1 ≤ D := hsum.symm.le.trans (Finset.sum_le_sum fun i _ => lower i)
  have pos : 0 < D := zero_lt_one.trans_le hd
  refine ⟨hd, fun i => div_nonneg ((hp i).trans (lower i)) pos.le, ?_⟩
  rw [← Finset.sum_div]
  exact div_self pos.ne'

end SingleSign
#print axioms SingleSign.ratio_lower
#print axioms SingleSign.normalized_negative
#print axioms SingleSign.normalized_positive
