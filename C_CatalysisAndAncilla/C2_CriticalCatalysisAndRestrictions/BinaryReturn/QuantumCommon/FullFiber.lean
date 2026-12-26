import QuantumCommon.MinProfile
import QuantumCommon.CatCompress
import QuantumCommon.FiveCeiling

/-! From positive-length unassisted tables to complete fixed-catalyst tables.
Compression is used only in the upper bound. The universal witness is
obtained separately, by reusing one optimal one-copy commuting catalyst. -/

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {d c : ℕ} {X Y : Experiment 2 d}

theorem irreducible_binary_injective (hd : 2 ≤ d) (hi : IsIrreducibleExperiment X) :
    Function.Injective X := by
  have hne : X 0 ≠ X 1 := by
    intro he
    have hsame (i : Fin 2) : X i = X 0 := by
      fin_cases i
      · rfl
      · exact he.symm
    obtain ⟨a, ha⟩ := hi (X 0) (fun i => by rw [hsame i])
    let M : Matrix (Fin d) (Fin d) ℂ := fun _ _ => 1
    obtain ⟨b, hb⟩ := hi M (fun i => by
      rw [hsame i, ha, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    let u : Fin d := ⟨0, by omega⟩
    let v : Fin d := ⟨1, by omega⟩
    have huv : u ≠ v := by simp [u, v]
    have e := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A u v) hb
    simp [M, huv] at e
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne e).elim
  · exact (hne e.symm).elim
  · rfl

private theorem positive_ceiling (hd : 2 ≤ d)
    (hx : IsFaithfulExperiment X) (hy : IsValidExperiment Y) (ix : IsIrreducibleExperiment X)
    (cap : ∀ n m, 0 < n → plainBlocks X Y n m → m ≤ n)
    {K : Experiment 2 c} (hk : PairwiseAux K) {n m : ℕ} (hn : 0 < n)
    (hf : fixedBlocks X Y K n m) : m ≤ n := by
  obtain ⟨_, L, _, hl, g, _⟩ := cat_compress X Y K hx hy hk n m hf
  have hu : (1 : ℝ) ∈ upperBounds (blockSlopes (plainBlocks X Y)) := by
    rintro _ ⟨p, q, hp, hq, rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p), one_mul]
    exact_mod_cast cap p q hp hq
  have bound := faithful_slope_bound X Y L (by omega)
    ((critical_faithful_iff X).mpr ((cat_faithful_iff X).mp hx))
    (irreducible_binary_injective hd ix)
    ((critical_valid_iff Y).mpr ((cat_valid_iff Y).mp hy)) hl zero_le_one hu
  have hm : (m : ℝ) / n ≤ 1 := bound ⟨n, m, hn, g, rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul] at hm
  exact_mod_cast hm

/-- A zero-input gain would yield a positive-input gain by running it twice. -/
theorem binary_overlap_ceiling (hd : 2 ≤ d)
    (hx : IsFaithfulExperiment X) (hy : IsValidExperiment Y) (ix : IsIrreducibleExperiment X)
    (cap : ∀ n m, 0 < n → plainBlocks X Y n m → m ≤ n)
    {K : Experiment 2 c} (hk : PairwiseAux K)
    {n m : ℕ} (hf : fixedBlocks X Y K n m) : m ≤ n := by
  by_cases hz : n = 0
  · subst n
    have stable := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
    have bound := positive_ceiling hd hx hy ix cap hk (by decide)
      (stable.add (stable.add hf hf) (stable.empty 1))
    omega
  exact positive_ceiling hd hx hy ix cap hk (Nat.pos_of_ne_zero hz) hf

theorem Realizes.ceiling (h : Realizes S X Y) {K : Experiment 2 c} (hk : PairwiseAux K)
    {n m : ℕ} (hf : fixedBlocks X Y K n m) : m ≤ n := by
  refine binary_overlap_ceiling (le_trans (by decide) h.hd) h.hx h.hy.isValid h.ix ?_ hk hf
  intro p q hp hq
  have hlo := (h.plain p q hp).mp hq
  omega

/-- For any admissible fixed auxiliary the only undetermined entries are diagonal. -/
theorem Realizes.fixed_iff (h : Realizes S X Y) {K : Experiment 2 c} (hk : PairwiseAux K)
    (n m : ℕ) : fixedBlocks X Y K n m ↔ m < n ∨ (m = n ∧ fixedBlocks X Y K n n) := by
  constructor
  · intro hf
    rcases lt_or_eq_of_le (h.ceiling hk hf) with hlt | rfl
    · exact .inl hlt
    · exact .inr ⟨rfl, hf⟩
  · rintro (hlt | ⟨rfl, hf⟩)
    · exact exact_kron ((h.plain n m (by omega)).mpr (.inl hlt)) (exact_id K)
    · exact hf

/-- Arbitrarily many two-dimensional requests reduce to their diagonal
part plus the common ceiling, without changing the register. -/
theorem Realizes.requests_iff (h : Realizes S X Y) {K : Experiment 2 c} (hk : PairwiseAux K)
    (T : ℕ → ℕ → Prop) :
    (∀ n m, T n m → fixedBlocks X Y K n m) ↔
      (∀ n m, T n m → m ≤ n) ∧ (∀ n, T n n → fixedBlocks X Y K n n) := by
  refine ⟨fun f => ⟨fun n m g => h.ceiling hk (f n m g), fun n => f n n⟩, ?_⟩
  rintro ⟨cap, diag⟩ n m g
  apply (h.fixed_iff hk n m).mpr
  rcases lt_or_eq_of_le (cap n m g) with hlt | rfl
  · exact .inl hlt
  · exact .inr ⟨rfl, diag _ g⟩

theorem Realizes.plain_all (h : Realizes S X Y) (n m : ℕ) :
    plainBlocks X Y n m ↔ m < n ∨ (m = n ∧ n ∈ S) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨K, hk, _⟩ := h.witness 1 (by decide)
    constructor
    · intro g
      have bound := h.ceiling (faithful_aux_pairwise hk) (exact_kron g (exact_id K))
      exact .inr ⟨Nat.eq_zero_of_le_zero bound, S.zero_mem⟩
    · rintro (hlt | ⟨rfl, _⟩)
      · exact (Nat.not_lt_zero _ hlt).elim
      · exact (plain_stable X Y (fun i => (h.hx i).2) (fun i => (h.hy i).2)).empty 0
  exact h.plain n m (Nat.pos_of_ne_zero hn)

theorem Realizes.table_iff (h : Realizes S X Y) {K : Experiment 2 c} (hk : PairwiseAux K) :
    (∀ n m, fixedBlocks X Y K n m ↔ m ≤ n) ↔ ∀ n, fixedBlocks X Y K n n := by
  refine ⟨fun g n => (g n n).mpr le_rfl, fun g n m => ⟨h.ceiling hk, ?_⟩⟩
  exact (fixed_stable X Y K (fun i => (h.hx i).2) (fun i => (h.hy i).2)).down (g n)

theorem Realizes.full_table (h : Realizes S X Y) :
    ∃ K : Experiment 2 (minCatDim S 1), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n m, fixedBlocks X Y K n m ↔ m ≤ n := by
  obtain ⟨K, hk, hc, hf⟩ := h.witness 1 (by decide)
  refine ⟨K, hk, hc, (h.table_iff (faithful_aux_pairwise hk)).mpr (fun n => ?_)⟩
  simpa only [one_mul, add_zero] using h.extend_fixed hf n 0 S.zero_mem

theorem Realizes.full_bound (h : Realizes S X Y) (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n m, fixedBlocks X Y K n m ↔ m ≤ n) ↔ minCatDim S 1 ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n m, fixedBlocks X Y K n m ↔ m ≤ n) ↔ minCatDim S 1 ≤ b) := by
  obtain ⟨K, hk, hc, hf⟩ := h.full_table
  constructor
  · exact ⟨fun ⟨c, le, L, hl, f⟩ =>
      (h.all_bound b).1.mp ⟨c, le, L, hl, (h.table_iff hl).mp f⟩,
      fun le => ⟨_, le, K, faithful_aux_pairwise hk, hf⟩⟩
  · exact ⟨fun ⟨c, le, L, hl, hcomm, f⟩ => (h.all_bound b).2.mp
      ⟨c, le, L, hl, hcomm, (h.table_iff (faithful_aux_pairwise hl)).mp f⟩,
      fun le => ⟨_, le, K, hk, hc, hf⟩⟩

end QuantumCommon
