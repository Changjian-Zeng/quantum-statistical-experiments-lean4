import QuantumCommon.ResidueResponse
import QuantumCommon.PrimeIndex

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g N d : ℕ} {X Y : Experiment 2 d}

/-- For the prime positions, the individual yes/no pattern has exactly
the same bound as the collection of its positive entries alone. -/
theorem Realizes.response_pattern (r : Realizes S X Y) (p : LengthPeriod S g N)
    (D : Finset ℕ) (hd : D ⊆ g.primeFactors) :
    (∃ K : Experiment 2 (∏ i ∈ D, i), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ i ∈ g.primeFactors, responds g X Y K (g/i) ↔ i ∈ D) ∧
    ∀ c (K : Experiment 2 c), PairwiseAux K →
      (∀ i ∈ D, responds g X Y K (g/i)) → (∏ i ∈ D, i) ≤ c := by
  constructor
  · obtain ⟨h,hg,eq,test⟩ := prime_index_pattern g p.pos D hd
    obtain ⟨K,hk,hc,hf⟩ := r.response_witness p hg
    rw [← eq]
    exact ⟨K,hk,hc,fun i hi => (hf _).trans (test i hi)⟩
  · intro c K hk pos
    obtain ⟨h,hg,hb,hf⟩ := r.response_lower p hk
    apply (prime_index g p.pos D hd c).mp
    refine ⟨h,hg,hb,?_⟩
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact (hf _).mp (pos i hi)

/-- The largest shattered cardinality of eventual responses is the number
of distinct prime factors of g, with no assumption on the early lengths. -/
theorem Realizes.response_dimension (r : Realizes S X Y) (p : LengthPeriod S g N) :
    IsGreatest {k : ℕ | ∃ F : Finset ℕ, ResponseShattered X Y g F ∧ F.card = k}
      g.primeFactors.card := by
  constructor
  · refine ⟨primeRequests g,?_,primeRequests_card g⟩
    intro P
    classical
    let D := g.primeFactors.filter (fun i => P (g/i))
    obtain ⟨⟨K,hk,_,pattern⟩,_⟩ := r.response_pattern p D (Finset.filter_subset _ _)
    refine ⟨_,K,faithful_aux_pairwise hk,?_⟩
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    rw [pattern i hi]
    exact (Finset.mem_filter.trans (and_iff_right hi))
  · rintro _ ⟨F,hF,rfl⟩
    exact r.response_upper p hF

/-- Two different questions have the same answer on a pure progression:
how many simultaneous feasibility tests are necessary, and how many
residue positions can carry independent eventual responses? -/
theorem Realizes.helly_response (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (k : ℕ) :
    DimensionBoundHelly X Y k ↔ ∀ F : Finset ℕ, ResponseShattered X Y g F → F.card ≤ k := by
  rw [r.bound_helly_iff p]
  constructor
  · exact fun h _ hf => (r.response_upper p hf).trans h
  · intro h
    obtain ⟨F,hF,e⟩ := (r.response_dimension p).1
    exact e ▸ h F hF

end QuantumCommon
