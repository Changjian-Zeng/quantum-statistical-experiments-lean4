import QuantumCommon.EnergyWeight

/-! Summing multiplicities by the number of occurrences of the second level. -/
namespace QuantumCommon

theorem spin_mult_sum (n r : ℕ) :
    (∑ b ∈ Finset.range (r+1),
      ((n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ)))) =
      (n.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    simp

theorem spin_level (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    ∑ b ∈ Finset.range (min k (n-k)+1), spinWeight p n b (k-b) =
    p^k * (1-p)^(n-k) * (n.choose k : ℝ) := by
  have he : n.choose (min k (n-k)) = n.choose k := by
    rcases le_total k (n-k) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.choose_symm hk]
  conv_rhs => rw [← he, ← spin_mult_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.mp hb
  rw [spinWeight, show n-b-(k-b) = n-k by omega, show b+(k-b) = k by omega]
  ring

private theorem spin_row (p : ℝ) (n b : ℕ) (hb : 2*b ≤ n) :
    (∑ i : Fin (n-2*b+1), spinWeight p n b i) =
    ∑ k ∈ Finset.range (n+1), if b ≤ min k (n-k) then spinWeight p n b (k-b) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => b+i.val) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i _ j _ he
    exact Fin.ext (Nat.add_left_cancel he)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k-b, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  · intro i _
    rw [Nat.add_sub_cancel_left]

theorem spin_mass (p : ℝ) (n : ℕ) :
    ∑ b ∈ Finset.range (n/2+1), ∑ i : Fin (n-2*b+1), spinWeight p n b i = 1 := by
  calc
    _ = ∑ b ∈ Finset.range (n/2+1), ∑ k ∈ Finset.range (n+1),
          if b ≤ min k (n-k) then spinWeight p n b (k-b) else 0 :=
      Finset.sum_congr rfl fun b hb => spin_row p n b (by rw [Finset.mem_range] at hb; omega)
    _ = ∑ k ∈ Finset.range (n+1), p^k * (1-p)^(n-k) * (n.choose k : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have he : (Finset.range (n/2+1)).filter (fun b => b ≤ min k (n-k)) =
          Finset.range (min k (n-k)+1) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.sum_filter, he, spin_level p n k (by omega)]
    _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

end QuantumCommon
