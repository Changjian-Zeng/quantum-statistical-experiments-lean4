import QuantumCommon.SharpLength
import QuantumCommon.MinProfile
import QuantumCommon.BitActivation

/-! Neither the entire unaided diagonal nor the optimal dimension for every
family of diagonal requests determines whether the catalyst can commute. -/
namespace QuantumCommon
open QuantumCat
variable {d : ℕ} {X Y : Experiment 2 d}

def diagonalDimensionBound (X Y : Experiment 2 d) (T : ℕ → Prop) (b : ℕ) : Prop :=
  ∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧ ∀ n, T n → fixedBlocks X Y K n n

def commutingDimensionBound (X Y : Experiment 2 d) (T : ℕ → Prop) (b : ℕ) : Prop :=
  ∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
    ∀ n, T n → fixedBlocks X Y K n n

private theorem forget_commutation {T : ℕ → Prop} {b : ℕ}
    (h : commutingDimensionBound X Y T b) : diagonalDimensionBound X Y T b := by
  obtain ⟨c, hb, K, hk, _, f⟩ := h
  exact ⟨c, hb, K, hk, f⟩

theorem adjacent_two_iff (n : ℕ) : n ∈ adjacentLengths 2 ↔ n ≠ 1 := by
  obtain ⟨_, _, tail, gap⟩ := sharp_length_submonoid 2 (by decide)
  constructor
  · rintro hn rfl
    exact gap hn
  · intro hn
    by_cases h : n = 0
    · subst n
      exact (adjacentLengths 2).zero_mem
    exact tail n (by omega)

theorem Realizes.one_gap_plain (h : Realizes (adjacentLengths 2) X Y) (n : ℕ) :
    plainBlocks X Y n n ↔ n ≠ 1 := by
  by_cases hn : n = 0
  · subst n
    exact iff_of_true
      ((plain_stable X Y (fun i => (h.hx i).2) (fun i => (h.hy i).2)).empty 0) (by decide)
  simp [h.plain n n (Nat.pos_of_ne_zero hn), adjacent_two_iff]

private theorem scalar_for_requests (T : ℕ → Prop) (b : ℕ) (hb : 0 < b)
    (p : ∀ n, T n → plainBlocks X Y n n) : commutingDimensionBound X Y T b := by
  obtain ⟨K, hk, hc, _⟩ := bit_scalar_witness
  exact ⟨1, hb, K, faithful_aux_pairwise hk, hc, fun n hn => exact_kron (p n hn) (exact_id K)⟩

theorem Realizes.one_gap_bound (h : Realizes (adjacentLengths 2) X Y) (T : ℕ → Prop)
    (b : ℕ) :
    (diagonalDimensionBound X Y T b ↔ 0 < b ∧ (¬ T 1 ∨ 2 ≤ b)) ∧
    (commutingDimensionBound X Y T b ↔ 0 < b ∧ (¬ T 1 ∨ 2 ≤ b)) := by
  have hc := (sharp_length_cost 2 (by decide)).1
  have lo : diagonalDimensionBound X Y T b → 0 < b ∧ (¬ T 1 ∨ 2 ≤ b) := by
    rintro ⟨c, hb, K, hk, f⟩
    refine ⟨lt_of_lt_of_le hk.1 hb, or_iff_not_imp_left.mpr fun ht => ?_⟩
    rw [← hc]
    exact (h.lower 1 (by decide) K hk (f 1 (not_not.mp ht))).trans hb
  have hi : 0 < b ∧ (¬ T 1 ∨ 2 ≤ b) → commutingDimensionBound X Y T b := by
    rintro ⟨hb, ht | h2⟩
    · exact scalar_for_requests T b hb fun n hn =>
        (h.one_gap_plain n).mpr (by rintro rfl; exact ht hn)
    · obtain ⟨c, he, K, hk, hj, f⟩ := (h.all_bound b).2.mpr (hc.le.trans h2)
      exact ⟨c, he, K, faithful_aux_pairwise hk, hj, fun n _ => f n⟩
  exact ⟨⟨lo, fun p => forget_commutation (hi p)⟩, ⟨fun p => lo (forget_commutation p), hi⟩⟩

theorem bit_commuting_bound (T : ℕ → Prop) (b : ℕ) :
    commutingDimensionBound binaryCatX4 binaryCatY4 T b ↔ 0 < b ∧ ¬ T 1 := by
  constructor
  · rintro ⟨c, hb, K, hk, hc, f⟩
    exact ⟨lt_of_lt_of_le hk.1 hb, fun ht => (bit_one_requires_noncommuting K hk (f 1 ht)).1 hc⟩
  · rintro ⟨hb, ht⟩
    exact scalar_for_requests T b hb fun n hn =>
      (bit_plain_iff n).mpr (by rintro rfl; exact ht hn)

/-- The first pair admits an optimal commuting register of dimension two
at length one. For the second pair even unbounded commuting dimension fails.
Both pairs are faithful and irreducible. Only equal lengths are compared. -/
theorem diagonal_distinction :
    ∃ X Y : Experiment 2 6, Realizes (adjacentLengths 2) X Y ∧
      IsFaithfulExperiment binaryCatX4 ∧ IsFaithfulExperiment binaryCatY4 ∧
      IsIrreducibleExperiment binaryCatX4 ∧ IsIrreducibleExperiment binaryCatY4 ∧
      (∀ n, plainBlocks X Y n n ↔ plainBlocks binaryCatX4 binaryCatY4 n n) ∧
      (∀ T b, diagonalDimensionBound X Y T b ↔ diagonalDimensionBound binaryCatX4 binaryCatY4 T b) ∧
      (∀ T b, commutingDimensionBound X Y T b ↔ 0 < b ∧ (¬ T 1 ∨ 2 ≤ b)) ∧
      (∀ T b, commutingDimensionBound binaryCatX4 binaryCatY4 T b ↔ 0 < b ∧ ¬ T 1) := by
  obtain ⟨X, Y, h, _⟩ := sharp_length_quantum_dim 2 (by decide)
  obtain ⟨hx, hy, ix, iy, _⟩ := bit_activation
  exact ⟨X, Y, h, hx, hy, ix, iy,
    fun n => (h.one_gap_plain n).trans (bit_plain_iff n).symm,
    fun T b => (h.one_gap_bound T b).1.trans (bit_family_bound T b).symm,
    fun T b => (h.one_gap_bound T b).2, bit_commuting_bound⟩

end QuantumCommon
