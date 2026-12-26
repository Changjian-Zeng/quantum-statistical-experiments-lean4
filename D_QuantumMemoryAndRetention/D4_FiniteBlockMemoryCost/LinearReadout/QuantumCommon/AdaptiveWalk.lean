import QuantumCommon.AdaptiveMiddle

/-! A monotone path yields increments with separate estimates for both ends. -/
namespace QuantumCommon

theorem adaptive_walk (C : ℕ → ℂ) (S : ℕ → ℝ) {n k : ℕ}
    (hk : k ≤ n) (hs0 : S 0 = 0) (hsn : S n = ‖C n‖)
    (hstep : ∀ i, i < n → S i ≤ S (i+1) ∧ S (i+1) - S i ≤ ‖C (i+1) - C i‖)
    (hleft : ∀ i, i ≤ k → S i ≤ ‖C i‖)
    (hright : ∀ i, k ≤ i → i ≤ n → ‖C n‖ - S i ≤ ‖C n - C i‖) :
    ∃ r : ℕ → ℝ, (∀ i, i < n → 0 ≤ r i) ∧
      (∀ i, i < n → r i ≤ 2 * ‖C (i+1) - C i‖) ∧
      (∑ i ∈ Finset.range n, r i) = ‖C n‖ ∧
      (∀ i, i ≤ k → ‖C n‖ * (∑ a ∈ Finset.range i, r a) ≤ 2 * ‖C i‖^2) ∧
      (∀ i, k ≤ i → i ≤ n →
        ‖C n‖ * (∑ a ∈ Finset.Ico i n, r a) ≤ 2 * ‖C n - C i‖^2) := by
  let g := fun i => adaptiveMiddle ‖C n‖ (S i)
  let r := fun i => g (i+1) - g i
  have hn := norm_nonneg (C n)
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : S i ≤ S j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hstep j (by omega)).1
  have hg0 : g 0 = 0 := by rw [show g 0 = adaptiveMiddle ‖C n‖ (S 0) from rfl, hs0,
    adaptive_middle_zero hn]
  have hgn : g n = ‖C n‖ := by rw [show g n = adaptiveMiddle ‖C n‖ (S n) from rfl, hsn,
    adaptive_middle_full hn]
  have hsum (i : ℕ) : (∑ a ∈ Finset.range i, r a) = g i := by
    unfold r
    rw [Finset.sum_range_sub, hg0, sub_zero]
  refine ⟨r, ?_, ?_, (hsum n).trans hgn, ?_, ?_⟩
  · intro i hi
    exact (adaptive_middle_step hn (hstep i hi).1).1
  · intro i hi
    exact (adaptive_middle_step hn (hstep i hi).1).2.trans
      (mul_le_mul_of_nonneg_left (hstep i hi).2 (by norm_num))
  · intro i hi
    rw [hsum]
    have hpos : 0 ≤ S i := hs0 ▸ hmono 0 i (Nat.zero_le _) (hi.trans hk)
    exact (adaptive_middle_left hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (hleft i hi) 2) (by norm_num))
  · intro i hi hi'
    have he : Finset.range n = Finset.range i ∪ Finset.Ico i n := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint (Finset.range i) (Finset.Ico i n) := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      exact (not_le_of_gt (Finset.mem_range.mp ha)) (Finset.mem_Ico.mp hb).1
    have ht := (hsum n).trans hgn
    rw [he, Finset.sum_union hd, hsum] at ht
    have hs : (∑ a ∈ Finset.Ico i n, r a) = ‖C n‖ - g i := by linarith only [ht]
    have hpos : 0 ≤ ‖C n‖ - S i := sub_nonneg.mpr ((hmono i n hi' le_rfl).trans_eq hsn)
    rw [hs]
    exact (adaptive_middle_right hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (hright i hi hi') 2) (by norm_num))

end QuantumCommon
