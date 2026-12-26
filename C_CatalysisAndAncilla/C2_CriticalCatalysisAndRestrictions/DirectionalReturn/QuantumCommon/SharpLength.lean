import QuantumCommon.Consecutive
import QuantumCommon.MinProfile

/-! Optimal onset of unassisted equal-length conversion and the
catalytic costs of the first and last gaps. These differ when k > 2. -/
namespace QuantumCommon
open QuantumCat

/-- The closure, rather than an unspecified additive set, fixes both endpoints
of the gap pattern and the two generators used for the dimension bound. -/
def adjacentLengths (k : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (({k, k+1} : Finset ℕ) : Set ℕ)

theorem sharp_length_submonoid (k : ℕ) (hk : 2 ≤ k) :
    k ∈ adjacentLengths k ∧ k+1 ∈ adjacentLengths k ∧
    (∀ n, k*(k-1) ≤ n → n ∈ adjacentLengths k) ∧ k*(k-1)-1 ∉ adjacentLengths k := by
  obtain ⟨S, h0, ha, hl, hr, hn⟩ := consecutive_sharp k hk
  let T : AddSubmonoid ℕ := { carrier := {n | S n}, zero_mem' := h0, add_mem' := fun {a b} => ha a b }
  have sub : adjacentLengths k ≤ T := by
    apply AddSubmonoid.closure_le.mpr
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hl
    · exact hr
  have left : k ∈ adjacentLengths k := AddSubmonoid.subset_closure (by simp)
  have right : k+1 ∈ adjacentLengths k := AddSubmonoid.subset_closure (by simp)
  exact ⟨left, right, consecutive_fill (S := fun n => n ∈ adjacentLengths k)
    (adjacentLengths k).zero_mem (fun _ _ => (adjacentLengths k).add_mem)
    k (by omega) left right, fun h => hn (sub h)⟩

/-- Whenever a nonempty tail starts immediately after a positive gap,
doubling that gap already lands in the tail. -/
theorem last_gap_cost_two {S : AddSubmonoid ℕ} {g : ℕ} (hg : 0 < g)
    (miss : g ∉ S) (hit : ∀ n, g < n → n ∈ S) : minCatDim S g = 2 := by
  have h₂ := hit (2*g) (by omega)
  have hs : ∃ a ∈ S, 0 < a := ⟨2*g, h₂, by omega⟩
  have hle : minCatDim S g ≤ 2 := minCatDim_le_of_mul_mem (by decide) h₂
  have hpos := minCatDim_pos hs g
  have hne := mt (minCatDim_eq_one_iff hs g).mp miss
  omega

theorem sharp_length_cost (k : ℕ) (hk : 2 ≤ k) :
    minCatDim (adjacentLengths k) 1 = k ∧
    minCatDim (adjacentLengths k) (k*(k-1)-1) = 2 ∧
    ∀ n, k*(k-1) ≤ n → minCatDim (adjacentLengths k) n = 1 := by
  let G : Finset ℕ := {k, k+1}
  have hne : G.Nonempty := ⟨k, by simp [G]⟩
  have hpos : ∀ g ∈ G, 0 < g := by
    intro g hg
    simp [G] at hg
    omega
  have hmin : G.min' hne = k := by
    have hle := Finset.min'_le G k (by simp [G])
    apply le_antisymm hle
    apply Finset.le_min'
    intro g hg
    simp [G] at hg
    omega
  obtain ⟨left, _, hit, miss⟩ := sharp_length_submonoid k hk
  have hlo : 2 ≤ k*(k-1) := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨(min_generator_eq_minCatDim_one hne hpos).trans hmin,
    last_gap_cost_two (by omega) miss (fun n hn => hit n (by omega)),
    fun n hn => (minCatDim_eq_one_iff ⟨k, left, by omega⟩ n).mpr (hit n hn)⟩

/-- One pair of experiments witnesses both the adjacent hits and the exact
least onset of the full tail. Earlier isolated hits are allowed. -/
structure SharpLength {d : ℕ} (X Y : Experiment 2 d) (k : ℕ) : Prop where
  left : plainBlocks X Y k k
  right : plainBlocks X Y (k+1) (k+1)
  gap : ¬ plainBlocks X Y (k*(k-1)-1) (k*(k-1)-1)
  tail : ∀ N : ℕ, (∀ n, N ≤ n → plainBlocks X Y n n) ↔ k*(k-1) ≤ N

theorem Realizes.adjacent_cutoff {k d : ℕ} {X Y : Experiment 2 d} (hk : 2 ≤ k)
    (h : Realizes (adjacentLengths k) X Y) : SharpLength X Y k := by
  have eqv (n : ℕ) (hn : 0 < n) : plainBlocks X Y n n ↔ n ∈ adjacentLengths k := by
    simp [h.plain n n hn]
  obtain ⟨left, right, hit, miss⟩ := sharp_length_submonoid k hk
  have hlo : 2 ≤ k*(k-1) := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  have gap := mt (eqv (k*(k-1)-1) (by omega)).mp miss
  refine ⟨(eqv _ (by omega)).mpr left, (eqv _ (by omega)).mpr right, gap, ?_⟩
  intro N
  constructor
  · intro hN
    by_contra! hlt
    exact gap (hN _ (by omega))
  · intro hN n hn
    exact (eqv _ (by omega)).mpr (hit n (hN.trans hn))

theorem sharp_length_quantum (k : ℕ) (hk : 2 ≤ k) :
    ∃ d, ∃ X Y : Experiment 2 d, Realizes (adjacentLengths k) X Y ∧ SharpLength X Y k := by
  obtain ⟨d, X, Y, h⟩ := realize_lengths (adjacentLengths k)
    ⟨k, (sharp_length_submonoid k hk).1, by omega⟩
  exact ⟨d, X, Y, h, h.adjacent_cutoff hk⟩

/-- The explicit two-generator realization needs only k+4 dimensions.
This is an attained dimension, not a lower bound on realization dimensions. -/
theorem sharp_length_quantum_dim (k : ℕ) (hk : 2 ≤ k) :
    ∃ X Y : Experiment 2 (k+4), Realizes (adjacentLengths k) X Y ∧ SharpLength X Y k := by
  let G : Finset ℕ := {k, k+1}
  have hne : G.Nonempty := ⟨k, by simp [G]⟩
  have hpos : ∀ g ∈ G, 0 < g := by
    intro g hg
    simp [G] at hg
    omega
  have hmax : G.max' hne = k+1 := by
    apply le_antisymm _ (Finset.le_max' G (k+1) (by simp [G]))
    apply Finset.max'_le
    intro g hg
    simp [G] at hg
    omega
  have hd : submonoidDim hne = k+4 := by rw [submonoidDim, hmax]
  rw [← hd]
  have h := realize_generated hne hpos
  exact ⟨_, _, h, Realizes.adjacent_cutoff hk h⟩

/-- Both auxiliary classes have the same exact bound threshold for a *single*
auxiliary committed before the length is known. No dimension padding is used. -/
structure TailDimensionBound {d : ℕ} (X Y : Experiment 2 d) (N cost : ℕ) : Prop where
  pairwise : ∀ b, (∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
    ∀ n, N ≤ n → fixedBlocks X Y K n n) ↔ cost ≤ b
  commuting : ∀ b, (∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧
    K 0 * K 1 = K 1 * K 0 ∧ ∀ n, N ≤ n → fixedBlocks X Y K n n) ↔ cost ≤ b

/-- A positive last gap costs exactly two even if the same auxiliary must
also serve every subsequent length. Starting later costs exactly one. -/
theorem Realizes.last_gap_bound {d g : ℕ} {S : AddSubmonoid ℕ} {X Y : Experiment 2 d}
    (h : Realizes S X Y) (hg : 0 < g) (miss : g ∉ S) (hit : ∀ n, g < n → n ∈ S)
    (N : ℕ) (hN : g ≤ N) : TailDimensionBound X Y N (if N = g then 2 else 1) := by
  have hs : ∃ a ∈ S, 0 < a := ⟨g+1, hit _ (by omega), by omega⟩
  have cost : minCatDim S N = (if N = g then 2 else 1) := by
    split
    · subst N
      exact last_gap_cost_two hg miss hit
    · exact (minCatDim_eq_one_iff hs N).mpr (hit _ (by omega))
  have cover (m : ℕ) (hm : N ≤ m) : ∃ t s : ℕ, s ∈ S ∧ m = N*t+s := by
    rcases hm.eq_or_lt with rfl | hlt
    · exact ⟨1, 0, S.zero_mem, by simp⟩
    · exact ⟨0, m, hit _ (by omega), by simp⟩
  have bound (b : ℕ) := h.family_bound N b (by omega) (fun n => N ≤ n) le_rfl cover
  rw [← cost]
  exact ⟨fun b => (bound b).1, fun b => (bound b).2⟩

theorem Realizes.adjacent_bounds {k d : ℕ} {X Y : Experiment 2 d} (hk : 2 ≤ k)
    (h : Realizes (adjacentLengths k) X Y) :
    TailDimensionBound X Y 0 k ∧ TailDimensionBound X Y (k*(k-1)-1) 2 ∧ TailDimensionBound X Y (k*(k-1)) 1 := by
  obtain ⟨_, _, hit, miss⟩ := sharp_length_submonoid k hk
  have hlo : 2 ≤ k*(k-1) := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  have tail := h.last_gap_bound (by omega) miss (fun n hn => hit n (by omega))
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_, ?_⟩
  · simpa only [Nat.zero_le, true_implies, (sharp_length_cost k hk).1] using (h.all_bound b).1
  · simpa only [Nat.zero_le, true_implies, (sharp_length_cost k hk).1] using (h.all_bound b).2
  · simpa using tail _ le_rfl
  · simpa [show k*(k-1) ≠ k*(k-1)-1 by omega] using tail (k*(k-1)) (by omega)

end QuantumCommon
