import QuantumCommon.Realize
import QuantumCommon.PolicyBoundary

/-! Exact dimension bounds. If one catalyst works at n, the *same* catalyst
works throughout nℕ + S by reuse and tensoring with unaided conversions.
No closure under joins of dimension-bounded catalysts is assumed. -/

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {d c : ℕ} {X Y : Experiment 2 d}

/-- Neither faithfulness nor commutativity is needed to propagate a given witness. -/
theorem Realizes.extend_fixed (h : Realizes S X Y) {K : Experiment 2 c}
    {n : ℕ} (hf : fixedBlocks X Y K n n) (t s : ℕ) (hs : s ∈ S) :
    fixedBlocks X Y K (n*t+s) (n*t+s) := by
  have stable := fixed_stable X Y K (fun i => (h.hx i).2) (fun i => (h.hy i).2)
  apply stable.add (repeat_block stable hf t)
  by_cases hz : s = 0
  · subst s
    exact stable.empty 0
  · have free := (h.plain s s (Nat.pos_of_ne_zero hz)).mpr (.inr ⟨rfl, hs⟩)
    exact exact_kron free (exact_id K)

/-- A set of requested lengths T containing n and lying in nℕ + S has
the same optimal dimension as the single request n, even if T is infinite. -/
theorem Realizes.family_witness (h : Realizes S X Y) (n : ℕ) (hn : 0 < n)
    (T : ℕ → Prop) (ht : ∀ m, T m → ∃ t s : ℕ, s ∈ S ∧ m = n*t+s) :
    ∃ K : Experiment 2 (minCatDim S n), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ m, T m → fixedBlocks X Y K m m := by
  obtain ⟨K, hk, hc, hf⟩ := h.witness n hn
  refine ⟨K, hk, hc, fun m hm => ?_⟩
  obtain ⟨t, s, hs, rfl⟩ := ht m hm
  exact h.extend_fixed hf t s hs

/-- Exact threshold for two different admissibility classes. The bound is
on the dimension of a single register chosen *before* the length. -/
theorem Realizes.family_bound (h : Realizes S X Y) (n b : ℕ) (hn : 0 < n)
    (T : ℕ → Prop) (htn : T n)
    (ht : ∀ m, T m → ∃ t s : ℕ, s ∈ S ∧ m = n*t+s) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ m, T m → fixedBlocks X Y K m m) ↔ minCatDim S n ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ m, T m → fixedBlocks X Y K m m) ↔ minCatDim S n ≤ b) := by
  obtain ⟨K, hk, hc, hf⟩ := h.family_witness n hn T ht
  constructor
  · exact ⟨fun ⟨_, le, L, hl, f⟩ => (h.lower n hn L hl (f n htn)).trans le,
      fun le => ⟨_, le, K, faithful_aux_pairwise hk, hf⟩⟩
  · exact ⟨fun ⟨_, le, L, hl, _, f⟩ =>
      (h.lower n hn L (faithful_aux_pairwise hl) (f n htn)).trans le,
      fun le => ⟨_, le, K, hk, hc, hf⟩⟩

theorem Realizes.single_bound (h : Realizes S X Y) (n b : ℕ) (hn : 0 < n) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧ fixedBlocks X Y K n n) ↔
      minCatDim S n ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      fixedBlocks X Y K n n) ↔ minCatDim S n ≤ b) := by
  simpa only [forall_eq] using
    h.family_bound n b hn (fun m => m = n) rfl
      (fun _ he => ⟨1, 0, S.zero_mem, by simpa using he⟩)

theorem Realizes.all_bound (h : Realizes S X Y) (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ∀ n, fixedBlocks X Y K n n) ↔ minCatDim S 1 ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n, fixedBlocks X Y K n n) ↔ minCatDim S 1 ≤ b) := by
  simpa only [true_implies] using
    h.family_bound 1 b (by decide) (fun _ => True) trivial
      (fun m _ => ⟨m, 0, S.zero_mem, by simp⟩)

/-- Extending by free conversions and repetition can only decrease the
optimal cost. Zero output is excluded from the lower-bound argument. -/
theorem Realizes.profile_mono (h : Realizes S X Y) {n : ℕ} (hn : 0 < n)
    (t s : ℕ) (hs : s ∈ S) (hp : 0 < n*t+s) :
    minCatDim S (n*t+s) ≤ minCatDim S n := by
  obtain ⟨K, hk, _, hf⟩ := h.witness n hn
  exact h.lower _ hp K (faithful_aux_pairwise hk) (h.extend_fixed hf t s hs)

theorem Realizes.worst_cost (h : Realizes S X Y) :
    IsGreatest {b | ∃ n, 0 < n ∧ b = minCatDim S n} (minCatDim S 1) := by
  refine ⟨⟨1, by decide, rfl⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  simpa only [one_mul, add_zero] using h.profile_mono (by decide : 0 < 1)
    n 0 S.zero_mem (by simpa using hn)

end QuantumCommon
