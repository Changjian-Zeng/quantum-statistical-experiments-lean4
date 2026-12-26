import QuantumCommon.BitCeiling
import QuantumCommon.Distinction

/-! Tests of the whole feasible relation. No monotonicity in the entries
is assumed. In particular, a test can prescribe both hits and misses. -/
namespace QuantumCommon
open QuantumCat
variable {d : ℕ} {X Y : Experiment 2 d}

def tableTest (X Y : Experiment 2 d) (P : (ℕ → ℕ → Prop) → Prop) (b : ℕ)
    (comm : Bool) : Prop :=
  ∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
    (comm = true → K 0 * K 1 = K 1 * K 0) ∧ P (fixedBlocks X Y K)

/-- Two tables suffice: the original one and the one with the single gap
filled. The predicate sees exactly this table, not the witness implementing it. -/
theorem two_table_test (P : (ℕ → ℕ → Prop) → Prop) (b : ℕ) (comm : Bool)
    (base : ∀ n m, plainBlocks X Y n m ↔ m < n ∨ (m = n ∧ n ≠ 1))
    (cap : ∀ {c} {K : Experiment 2 c}, PairwiseAux K →
      ∀ {n m}, fixedBlocks X Y K n m → m ≤ n)
    (miss : ¬ tableTest X Y (fun F => F 1 1) 1 comm) :
    tableTest X Y P b comm ↔
      (0 < b ∧ P (plainBlocks X Y)) ∨
      (tableTest X Y (fun F => F 1 1) b comm ∧ P (fun n m => m ≤ n)) := by
  classical
  have eqn {c : ℕ} {K : Experiment 2 c} (hk : PairwiseAux K) :
      fixedBlocks X Y K = if fixedBlocks X Y K 1 1 then
        (fun n m => m ≤ n) else plainBlocks X Y := by
    funext n m
    apply propext
    have lift (h : plainBlocks X Y n m) : fixedBlocks X Y K n m :=
      exact_kron h (exact_id K)
    split
    · rename_i g
      refine ⟨cap hk, fun hm => ?_⟩
      by_cases p : m < n ∨ m = n ∧ n ≠ 1
      · exact lift ((base n m).mpr p)
      have hn : n = 1 := by omega
      have he : m = 1 := by omega
      subst n m
      exact g
    · rename_i g
      refine ⟨fun h => (base n m).mpr ?_, lift⟩
      have hi := cap hk h
      by_contra p
      have hn : n = 1 := by omega
      have he : m = 1 := by omega
      subst n m
      exact g h
  constructor
  · rintro ⟨c, hb, K, hk, hc, test⟩
    rw [eqn hk] at test
    split at test
    · rename_i g
      exact .inr ⟨⟨c, hb, K, hk, hc, g⟩, test⟩
    · exact .inl ⟨lt_of_lt_of_le hk.1 hb, test⟩
  · rintro (⟨hb, test⟩ | ⟨⟨c, hb, K, hk, hc, g⟩, test⟩)
    · obtain ⟨K, hk, hc, _⟩ := bit_scalar_witness
      have hp := faithful_aux_pairwise hk
      have hn : ¬ fixedBlocks X Y K 1 1 :=
        fun g => miss ⟨1, le_rfl, K, hp, fun _ => hc, g⟩
      exact ⟨1, hb, K, hp, fun _ => hc, by rw [eqn hp, ite_eq_right hn]; exact test⟩
    · exact ⟨c, hb, K, hk, hc, by rw [eqn hk, ite_eq_left g]; exact test⟩

private theorem one_test (h : Realizes (adjacentLengths 2) X Y) (b : ℕ) (comm : Bool) :
    tableTest X Y (fun F => F 1 1) b comm ↔ 2 ≤ b := by
  rw [← (sharp_length_cost 2 (by decide)).1]
  constructor
  · rintro ⟨c, hb, K, hk, _, g⟩
    exact (h.lower 1 (by decide) K hk g).trans hb
  · intro hb
    obtain ⟨K, hk, hc, g⟩ := h.witness 1 (by decide)
    exact ⟨_, hb, K, faithful_aux_pairwise hk, fun _ => hc, g⟩

private theorem one_bit_test (b : ℕ) (comm : Bool) :
    tableTest binaryCatX4 binaryCatY4 (fun F => F 1 1) b comm ↔ 2 ≤ b ∧ comm = false := by
  constructor
  · rintro ⟨c, hb, K, hk, hc, g⟩
    obtain ⟨hne, hle⟩ := bit_one_requires_noncommuting K hk g
    exact ⟨hle.trans hb, by cases comm; rfl; exact (hne (hc rfl)).elim⟩
  · rintro ⟨hb, rfl⟩
    obtain ⟨_, _, _, _, hk, _, _, g⟩ := bit_activation
    exact ⟨2, hb, binaryCatKubit, faithful_aux_pairwise hk, by simp, g 1⟩

theorem boolean_tables (h : Realizes (adjacentLengths 2) X Y)
    (P : (ℕ → ℕ → Prop) → Prop) (b : ℕ) :
    (tableTest X Y P b false ↔ tableTest binaryCatX4 binaryCatY4 P b false) ∧
    (tableTest X Y P b true ↔ tableTest X Y P b false) ∧
    (tableTest binaryCatX4 binaryCatY4 P b true ↔ 0 < b ∧ P (plainBlocks binaryCatX4 binaryCatY4)) := by
  have base (n m : ℕ) : plainBlocks X Y n m ↔ m < n ∨ (m = n ∧ n ≠ 1) := by
    rw [h.plain_all, adjacent_two_iff]
  have eqn : plainBlocks X Y = plainBlocks binaryCatX4 binaryCatY4 := by
    funext n m
    exact propext ((base n m).trans (bit_plain_full n m).symm)
  have r (comm : Bool) := two_table_test P b comm base (fun hk => h.ceiling hk)
    (fun g => (by decide : ¬ 2 ≤ 1) ((one_test h 1 comm).mp g))
  have q (comm : Bool) := two_table_test P b comm bit_plain_full (fun hk => bit_fixed_ceiling hk)
    (fun g => (by decide : ¬ 2 ≤ 1) ((one_bit_test 1 comm).mp g).1)
  rw [r false, r true, q false, q true, eqn]
  simp [one_test h, one_bit_test]

end QuantumCommon
