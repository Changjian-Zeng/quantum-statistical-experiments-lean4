import QuantumCommon.CatCompress
import QuantumCommon.FaithfulYield
import QuantumCommon.PolicyBoundary

namespace QuantumCommon
open QuantumCritical

theorem overlap_fourteen_iff {d : ℕ} (K : Experiment 2 d) (hk : PairwiseAux K)
    (n m : ℕ) (hn : 1 ≤ n) :
    fixedBlocks X14 Y14 K n m ↔ m < n := by
  constructor
  · intro h
    obtain ⟨_, L, _, hl, hf, _⟩ := cat_compress X14 Y14 K
      ((cat_faithful_iff X14).mpr ((critical_faithful_iff X14).mp isFaithful_X14))
      ((cat_faithful_iff Y14).mpr ((critical_faithful_iff Y14).mp isFaithful_Y14)).isValid
      hk n m h
    exact (fixed_fourteen_iff L hl n m hn).mp hf
  · intro hm
    exact exact_kron ((critical_yields n m hn).2.mpr hm) (exact_id K)

theorem overlap_five_ceiling {d : ℕ} (K : Experiment 2 d) (hk : PairwiseAux K)
    (n m : ℕ) (hn : 1 ≤ n) (h : fixedBlocks X5 Y5 K n m) : m ≤ n := by
  obtain ⟨_, L, _, hl, hf, _⟩ := cat_compress X5 Y5 K
    ((cat_faithful_iff X5).mpr ((critical_faithful_iff X5).mp isFaithful_X5))
    ((cat_faithful_iff Y5).mpr ((critical_faithful_iff Y5).mp isFaithful_Y5)).isValid
    hk n m h
  exact five_ceiling n m hn L hl hf

theorem overlap_fibers (n m : ℕ) (hn : 1 ≤ n) :
    ((∃ (d : ℕ) (K : Experiment 2 d), PairwiseAux K ∧ fixedBlocks X5 Y5 K n m) ↔ m ≤ n) ∧
    ((∃ (d : ℕ) (K : Experiment 2 d), PairwiseAux K ∧ fixedBlocks X14 Y14 K n m) ↔ m < n) := by
  have h := faithful_aux_pairwise faithful_bit
  constructor
  · constructor
    · rintro ⟨_,K,hk,hf⟩
      exact overlap_five_ceiling K hk n m hn hf
    · exact fun hm => ⟨2,K2,h,(fixed_five_iff n m hn).mpr hm⟩
  · constructor
    · rintro ⟨_,K,hk,hf⟩
      exact (overlap_fourteen_iff K hk n m hn).mp hf
    · exact fun hm => ⟨2,K2,h,(overlap_fourteen_iff K2 h n m hn).mpr hm⟩

theorem overlap_fourteen_endpoint {d : ℕ} (K : Experiment 2 d) (hk : PairwiseAux K) :
    IsLUB (blockSlopes (fixedBlocks X14 Y14 K)) (1 : ℝ) ∧
    IsLUB (eventualRates (fixedBlocks X14 Y14 K)) (1 : ℝ) ∧
    ¬ EventuallyFloor (fixedBlocks X14 Y14 K) 1 :=
  pred_rate (fixed_stable X14 Y14 K (fun i => (isFaithful_X14 i).2)
    (fun i => (isFaithful_Y14 i).2)) (overlap_fourteen_iff K hk)

end QuantumCommon
