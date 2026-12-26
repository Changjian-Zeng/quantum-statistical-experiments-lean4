import QuantumSpectral.Window

/-! Repeated blocks force eventual growth from any value above one.
The zero case is separate because a vanishing residue can hide growth. -/
namespace QuantumSpectral
open Filter

theorem repeat_bound (c : ℕ → ℝ) (h0 : c 0 = 1) (hn : ∀ n, 0 ≤ c n)
    (mul : ∀ m n, c m * c n ≤ c (m+n))
    (zero : c 1 = 0 → ∀ n, 0 < n → c n = 0)
    (often : ∃ᶠ n in atTop, c n ≤ 1) : ∀ n, c n ≤ 1 := by
  by_cases hz : c 1 = 0
  · intro n
    cases n with
    | zero => exact h0.le
    | succ n => rw [zero hz _ (Nat.succ_pos n)]; exact zero_le_one
  have pos (n : ℕ) : 0 < c n := by
    induction n with
    | zero => rw [h0]; exact zero_lt_one
    | succ n ih => exact (mul_pos ih (lt_of_le_of_ne (hn 1) (Ne.symm hz))).trans_le (mul n 1)
  intro k
  by_contra! hk
  have pk : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, h0] at hk; exact lt_irrefl _ hk
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.range k) c (Finset.nonempty_range_iff.mpr pk.ne')
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / c j) hk
  obtain ⟨n, hnN, low⟩ := frequently_atTop.mp often (N*k)
  have big : N ≤ n / k := (Nat.le_div_iff_mul_le pk).mpr hnN
  have powers (m : ℕ) : c k ^ m ≤ c (k*m) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (mul_le_mul_of_nonneg_right ih (hn k)).trans (mul _ _)
  have grow : 1 < c n := calc
    1 < c k ^ N * c j := (div_lt_iff₀ (pos j)).mp hN
    _ ≤ c (k * (n/k)) * c (n%k) :=
      mul_le_mul ((pow_le_pow_right₀ hk.le big).trans (powers _))
        (hj _ (Finset.mem_range.mpr (Nat.mod_lt n pk))) (hn _) (hn _)
    _ ≤ c (k * (n/k) + n%k) := mul _ _
    _ = c n := congrArg c (Nat.div_add_mod n k)
  exact (not_lt_of_ge low) grow

end QuantumSpectral
