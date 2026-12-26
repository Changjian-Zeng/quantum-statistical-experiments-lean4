import QuantumCommon.EnergyWeight

/-! Recursion of the multiplicity at each admissible index. -/
namespace QuantumCommon

def spinMult (n b : ℕ) : ℕ :=
  n.choose b - (if b = 0 then 0 else n.choose (b-1))

theorem spin_mult_real (n b : ℕ) (hb : 2*b ≤ n) :
    (spinMult n b : ℝ) =
      (n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ)) := by
  have hp := sub_pos.mp (spin_mult_pos hb)
  unfold spinMult
  split
  · simp
  · rename_i h
    rw [ite_eq_right h] at hp
    rw [Nat.cast_sub (by exact_mod_cast hp.le)]

theorem spin_mult_rec (n b : ℕ) (hb : 2*b ≤ n+1) :
    spinMult (n+1) b = (if 2*b ≤ n then spinMult n b else 0) +
      (if b=0 then 0 else spinMult n (b-1)) := by
  cases b with
  | zero => simp [spinMult]
  | succ k =>
    have he : (if 2*(k+1) ≤ n then spinMult n (k+1) else 0) =
        n.choose (k+1) - n.choose k := by
      split
      · simp [spinMult]
      · rw [Nat.choose_symm_of_eq_add (show n = k+1+k by omega), Nat.sub_self]
    have h₁ : n.choose k ≤ n.choose (k+1) := by
      by_cases h : 2*(k+1) ≤ n
      · exact Nat.choose_le_succ_of_lt_half_left (by omega)
      rw [Nat.choose_symm_of_eq_add (show n = k+1+k by omega)]
    rw [he, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one]
    unfold spinMult
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.choose_succ_succ]
    cases k with
    | zero => simp only [Nat.choose_zero_right, ite_true, Nat.succ_eq_add_one] at *; omega
    | succ k =>
      have h₂ : n.choose k ≤ n.choose (k+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
      rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.choose_succ_succ n k]
      simp only [Nat.succ_eq_add_one] at *
      omega

theorem spin_mult_step {I : Type} [Fintype I] (z : I → ℕ) (n b : ℕ) (hb : 2*b ≤ n+1)
    (hz : ∀ i, 2*z i ≤ n)
    (hc : ∀ a, 2*a ≤ n → (∑ i : I, if z i=a then 1 else 0 : ℕ) = spinMult n a) :
    (∑ i : I, ((if z i=b then 1 else 0) +
      (if 2*z i<n ∧ z i+1=b then 1 else 0)) : ℕ) = spinMult (n+1) b := by
  rw [Finset.sum_add_distrib, spin_mult_rec n b hb]
  congr 1
  · split
    · exact hc _ (by assumption)
    · apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (by have := hz i; omega)
  · split
    · apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (by omega)
    · rw [← hc (b-1) (by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> omega

end QuantumCommon
