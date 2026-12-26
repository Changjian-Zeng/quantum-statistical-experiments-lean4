import QuantumFlags.OrderedCounts
import QuantumFlags.Source

/-! Recover the exact multiplicity of each integer from all its cumulative counts.
This treats a shift and a common integer scale without enumerating the sample space. -/
namespace QuantumFlags

private theorem recover_atom (n a b d c N : ℕ) (q : ℕ → ℕ)
    (cuts : ∀ k, ((Finset.range N).filter fun u => q u ≤ k).card =
      c * binomialMass n a b d k) (k : ℕ) :
    ((Finset.range N).filter fun u => q u = k).card =
      c * ∑ i ∈ Finset.range (n+1), if i + d = k then n.choose i * a^i * b^(n-i) else 0 := by
  let w := fun i => n.choose i * a^i * b^(n-i)
  have strict : ((Finset.range N).filter fun u => q u < k).card =
      c * ∑ i ∈ Finset.range (n+1), if i + d < k then w i else 0 := by
    cases k with
    | zero => simp
    | succ l => simpa only [Nat.lt_succ_iff, w, binomialMass] using cuts l
  apply Nat.add_left_cancel (n := ((Finset.range N).filter fun u => q u < k).card)
  have split (x y : ℕ) : (if x < k then y else 0) + (if x = k then y else 0) =
      if x ≤ k then y else 0 := by split_ifs <;> omega
  calc
    _ = ((Finset.range N).filter fun u => q u ≤ k).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib, split]
    _ = _ := by
      rw [cuts k, strict, ← Nat.mul_add, ← Finset.sum_add_distrib]
      simp only [w, split, binomialMass]

theorem binomial_atom_card (n a b d c N : ℕ) (q : ℕ → ℕ)
    (cuts : ∀ k, ((Finset.range N).filter fun u => q u ≤ k).card =
      c * binomialMass n a b d k) (j : ℕ) (hj : j ≤ n) :
    ((Finset.range N).filter fun u => q u = j + d).card =
      c * (n.choose j * a^j * b^(n-j)) := by
  rw [recover_atom n a b d c N q cuts, Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (by
      intro i _ h
      exact ite_eq_right (by omega))]
  rw [ite_eq_left rfl]

theorem binomial_atom_index (n a b d c N : ℕ) (q : ℕ → ℕ)
    (cuts : ∀ k, ((Finset.range N).filter fun u => q u ≤ k).card =
      c * binomialMass n a b d k) (u : ℕ) (hu : u ∈ Finset.range N) :
    ∃ j, j ≤ n ∧ q u = j + d := by
  by_contra hn
  have pos : 0 < ((Finset.range N).filter fun v => q v = q u).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  rw [recover_atom n a b d c N q cuts, Finset.sum_eq_zero (by
    intro i hi
    exact ite_eq_right (fun e => hn ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), e.symm⟩)),
    Nat.mul_zero] at pos
  exact (Nat.lt_irrefl 0) pos

end QuantumFlags
