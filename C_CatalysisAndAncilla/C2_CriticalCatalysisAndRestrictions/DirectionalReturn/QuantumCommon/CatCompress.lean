import QuantumCommon.CatBlocks

/-! Compression at one requested block pair. The compressed auxiliary may
depend on the pair and channel. No faithfulness of the target is required. -/
namespace QuantumCommon
open QuantumCat
variable {h a b c : ℕ}

theorem cat_valid_power {Y : Experiment h b} (hy : IsValidExperiment Y) :
    ∀ m : ℕ, IsValidExperiment (expTensorPow Y m)
  | 0 => fun i => ⟨isPSD_one 1, by simpa [expTensorPow] using matTensorPow_trace (Y i) 0⟩
  | m + 1 => (cat_valid_power hy m).tensor hy

/-- Compression preserves dimension upper bounds and commutativity constraints,
including at empty block lengths. -/
theorem cat_compress (X : Experiment 2 a) (Y : Experiment 2 b) (K : Experiment 2 c)
    (hx : IsFaithfulExperiment X) (hy : IsValidExperiment Y) (hk : PairwiseAux K)
    (n m : ℕ) (g : fixedBlocks X Y K n m) :
    ∃ (d : ℕ) (L : Experiment 2 d), d ≤ c ∧ FaithfulAux L ∧ fixedBlocks X Y L n m ∧
      (K 0 * K 1 = K 1 * K 0 → L 0 * L 1 = L 1 * L 0) := by
  obtain ⟨d, L, hd, hle, hL, hconv, hcomm⟩ :=
    compress_nonorthogonal_catalyst_to_faithful (hx.tensorPow n) (cat_valid_power hy m)
      ((cat_pairwise_iff K).mpr hk) ((cat_fixed_iff X Y K n m).mpr g)
  exact ⟨d, L, hle, ⟨hd, (cat_faithful_iff L).mp hL⟩,
    (cat_fixed_iff X Y L n m).mp hconv, hcomm⟩

end QuantumCommon
