import QuantumCommon.PrimeLower

/-! Exact Boolean response patterns on the prime-indexed lengths.
Requiring a miss at every unrequested index adds no dimension cost. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g d : ℕ} {X Y : Experiment 2 d}

theorem Realizes.prime_pattern (r : Realizes S X Y) (per : LengthPeriod S g 0)
    (D : Finset ℕ) (hd : D ⊆ g.primeFactors) :
    (∃ K : Experiment 2 (∏ p ∈ D, p), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ p ∈ g.primeFactors, fixedBlocks X Y K (g/p) (g/p) ↔ p ∈ D) ∧
    ∀ c (K : Experiment 2 c), PairwiseAux K →
      (∀ p ∈ D, fixedBlocks X Y K (g/p) (g/p)) → (∏ p ∈ D, p) ≤ c := by
  have lower (E : Finset ℕ) (he : E ⊆ g.primeFactors) (c : ℕ) (K : Experiment 2 c)
      (hk : PairwiseAux K) (hit : ∀ p ∈ E, fixedBlocks X Y K (g/p) (g/p)) :
      (∏ p ∈ E, p) ≤ c := by
    apply (r.prime_bound per E he c).mp
    refine ⟨c, le_rfl, K, hk, ?_⟩
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact hit p hp
  refine ⟨?_, lower D hd⟩
  let F := fun n => n ∈ D.image (fun p => g/p)
  let b := ∏ p ∈ D, p
  have hb := (r.prime_bound per D hd b).mpr le_rfl
  obtain ⟨c, hc, K, hk, hcomm, f⟩ :=
    (r.full_demand per F b).2.mpr ((r.full_demand per F b).1.mp hb)
  have hi : ∀ p ∈ D, fixedBlocks X Y K (g/p) (g/p) :=
    fun p hp => f _ (Finset.mem_image_of_mem (fun q => g/q) hp)
  have eq : c = ∏ p ∈ D, p := le_antisymm hc (lower D hd c K (faithful_aux_pairwise hk) hi)
  subst c
  refine ⟨K, hk, hcomm, fun p hp => ⟨?_, hi p⟩⟩
  intro g'
  by_contra miss
  have sub : insert p D ⊆ g.primeFactors := Finset.insert_subset hp hd
  have h := lower _ sub _ K (faithful_aux_pairwise hk) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact g'
    · exact hi q hq)
  rw [Finset.prod_insert miss] at h
  have pos : 0 < ∏ q ∈ D, q := hk.1
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.mem_primeFactors.mp hp).1.one_lt pos
  rw [one_mul] at lt
  exact lt.not_ge h

end QuantumCommon
