import QuantumCommon.PrimeLower

/-! The prime-indexed test family has the same sharp bounds for the
arithmetic divisor criterion. Repeated factors of g are allowed. -/
namespace QuantumCommon

/-- Apply the pure-progression realization to transfer the exact joint
bound back to a statement purely about divisors. -/
theorem prime_index (g : ℕ) (hg : 0 < g) (D : Finset ℕ)
    (hd : D ⊆ g.primeFactors) (b : ℕ) :
    FullIndex (fun n => n ∈ D.image (fun p => g/p)) g b ↔ (∏ p ∈ D, p) ≤ b := by
  let S : AddSubmonoid ℕ :=
    { carrier := {n | g ∣ n}
      zero_mem' := dvd_zero _
      add_mem' := fun hx hy => dvd_add hx hy }
  have per : LengthPeriod S g 0 := ⟨hg, fun _ h => h, fun _ _ h => h⟩
  obtain ⟨d, X, Y, r⟩ := realize_lengths S per.nontrivial
  exact (r.full_demand per (fun n => n ∈ D.image (fun p => g/p)) b).1.symm.trans
    (r.prime_bound per D hd b)

/-- At the optimal index, any extra hit would force a strictly larger index. -/
theorem prime_index_pattern (g : ℕ) (hg : 0 < g) (D : Finset ℕ)
    (hd : D ⊆ g.primeFactors) :
    ∃ h : ℕ, h ∣ g ∧ g / h = (∏ p ∈ D, p) ∧
      ∀ p ∈ g.primeFactors, (h ∣ g/p ↔ p ∈ D) := by
  let b := ∏ p ∈ D, p
  obtain ⟨h, hh, hb, cover⟩ := (prime_index g hg D hd b).mpr le_rfl
  have lower := (prime_index g hg D hd (g/h)).mp ⟨h, hh, le_rfl, cover⟩
  refine ⟨h, hh, le_antisymm hb lower, fun p hp => ⟨?_, fun hD =>
    cover _ (Finset.mem_image_of_mem (fun q => g/q) hD)⟩⟩
  intro hit
  by_contra miss
  have sub : insert p D ⊆ g.primeFactors := Finset.insert_subset hp hd
  have bound : (∏ q ∈ insert p D, q) ≤ b := by
    apply (prime_index g hg _ sub b).mp
    refine ⟨h, hh, hb, ?_⟩
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hit
    · exact cover _ (Finset.mem_image_of_mem (fun q => g/q) hq)
  rw [Finset.prod_insert miss] at bound
  have pos : 0 < b := Finset.prod_pos fun _ hq => (Nat.mem_primeFactors.mp (hd hq)).1.pos
  have gt : b < p * b := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.mem_primeFactors.mp hp).1.one_lt pos
  exact gt.not_ge bound

end QuantumCommon
