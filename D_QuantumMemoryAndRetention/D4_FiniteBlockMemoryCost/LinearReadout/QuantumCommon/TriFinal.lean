import QuantumCommon.TriLower
import QuantumCommon.TriPair
import QuantumCommon.TriStates
import QuantumCommon.TripletUpper

/-! For three faithful rows, an exactly returned classical auxiliary with
pairwise overlapping supports reduces the required dimension from 3 to 2. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker ComplexOrder

theorem tri_memory_iff (k : ℕ) : ViaMemory k triX triX ↔ 3 ≤ k := by
  rw [block_memory_iff (by decide : 0 < 3) (fun i => (triX_pd i).posSemidef)]
  constructor
  · intro h
    simpa [Matrix.rank_one] using h 1 tri_minimal_one
  · exact fun h E _ => (Matrix.rank_le_card_width E).trans (by simpa using h)

theorem tri_joint_iff (k : ℕ) :
    ViaMemory k (fun i => triX i ⊗ₖ triD i) (fun i => triX i ⊗ₖ triD i) ↔ 2 ≤ k :=
  ⟨tri_pair_lower triX_pd triX_trace triD_nonorthogonal, fun h => memory_mono h triplet_upper⟩

theorem tri_counterexample :
    QuantumCat.IsFaithfulExperiment triX ∧ QuantumCat.IsPairwiseNonOrthogonal triD ∧
    ViaMemory 2 (fun i => triX i ⊗ₖ triD i) (fun i => triX i ⊗ₖ triD i) ∧
    ¬ ViaMemory 2 triX triX :=
  ⟨triX_faithful,triD_nonorthogonal,triplet_upper,
    fun h => (by decide : ¬ 3 ≤ 2) ((tri_memory_iff 2).mp h)⟩

end QuantumCommon
