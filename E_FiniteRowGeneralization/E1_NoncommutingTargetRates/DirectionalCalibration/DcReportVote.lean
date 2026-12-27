import QuantumCommon.Laws

namespace DirectionalCalibration
open QuantumCommon Finset

variable {D : Type} [DecidableEq D]

theorem majority_rule (n : ℕ) (o : D) :
    ∃ f : (Fin n → D) → D,
      (∀ w a, n < 2 * (univ.filter fun j => w j = a).card → f w = a) ∧
      ∀ w, f w ≠ o → ∃ j, w j = f w := by
  classical
  let votes (w : Fin n → D) (a : D) := univ.filter fun j => w j = a
  have hsum (w : Fin n → D) (a b : D) (h : a ≠ b) :
      (votes w a).card + (votes w b).card ≤ n := by
    have hd : Disjoint (votes w a) (votes w b) := by
      rw [Finset.disjoint_left]
      intro j hj hk
      exact h ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
    rw [← card_union_of_disjoint hd]
    simpa using card_le_univ (votes w a ∪ votes w b)
  have ex (w : Fin n → D) : ∃ a : D,
      (∀ b, n < 2 * (votes w b).card → a = b) ∧ (a ≠ o → ∃ j, w j = a) := by
    by_cases h : ∃ a, n < 2 * (votes w a).card
    · obtain ⟨a,ha⟩ := h
      refine ⟨a,fun b hb => ?_,fun _ => ?_⟩
      · by_contra hab
        have := hsum w a b hab
        omega
      · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (votes w a).card by omega)
        exact ⟨j,(mem_filter.mp hj).2⟩
    · exact ⟨o,fun b hb => (h ⟨b,hb⟩).elim,fun h => (h rfl).elim⟩
  choose f hf he using ex
  exact ⟨f,hf,he⟩

theorem vote_weight {n : ℕ} (w : Fin n → D) (a : D)
    (h : ¬n < 2 * (univ.filter fun j => w j = a).card) :
    1 ≤ ∏ j, if w j = a then (1:ℝ)/4 else 4 := by
  have hs := card_filter_add_card_filter_not (s := univ) (fun j => w j = a)
  rw [card_univ,Fintype.card_fin] at hs
  rw [prod_ite,prod_const,prod_const,one_div,inv_pow,inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))

variable [Fintype D]

theorem vote_error {n : ℕ} (f : (Fin n → D) → D)
    (hf : ∀ w a, n < 2 * (univ.filter fun j => w j = a).card → f w = a)
    (a : D) (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ha : 15 / 16 ≤ p a) :
    1 - (1/2 : ℝ) ^ n ≤ ∑ w, (if f w = a then (1:ℝ) else 0) * law p n w := by
  let g (i : D) : ℝ := if i = a then 1/4 else 4
  have hg (i : D) : 0 ≤ g i := by unfold g; split <;> norm_num
  have hsum : ∑ i, g i * p i ≤ 1/2 := by
    calc
      _ = ∑ i, (4 * p i - if i = a then 15/4 * p i else 0) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = a <;> simp [hi,g]
        ring
      _ ≤ 1/2 := by
        rw [sum_sub_distrib, ← mul_sum, hs, sum_ite_eq']
        simp only [mem_univ,ite_true]
        linarith
  rw [sub_le_comm]
  conv_lhs => lhs; rw [← law_sum p n hs]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ w : Fin n → D, ∏ j, g (w j) * p (w j) := by
      refine sum_le_sum fun w _ => ?_
      rw [prod_mul_distrib]
      change _ ≤ (∏ j, g (w j)) * law p n w
      split
      · rw [one_mul,sub_self]
        exact mul_nonneg (prod_nonneg fun _ _ => hg _) (law_nonneg p n hp w)
      · rename_i h
        rw [zero_mul,sub_zero]
        exact le_mul_of_one_le_left (law_nonneg p n hp w) (vote_weight w a (mt (hf w a) h))
    _ = (∑ i, g i * p i)^n := by
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        (Fintype.prod_sum (fun (_ : Fin n) (i : D) => g i * p i)).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hg i) (hp i)) hsum n

end DirectionalCalibration
