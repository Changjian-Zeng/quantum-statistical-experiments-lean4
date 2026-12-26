import QuantumCommon.CriticalRates
import QuantumCommon.FiveCeiling

namespace QuantumCommon
open QuantumCritical

theorem faithful_bit : FaithfulAux K2 :=
  ⟨by decide, (critical_faithful_iff K2).mp isFaithful_K2⟩

theorem fixed_five_iff (n m : ℕ) (hn : 1 ≤ n) :
    fixedBlocks X5 Y5 K2 n m ↔ m ≤ n := by
  refine ⟨five_ceiling n m hn K2 faithful_bit, fun hm => ?_⟩
  have hs := fixed_stable X5 Y5 K2 (fun i => (isFaithful_X5 i).2)
    (fun i => (isFaithful_Y5 i).2)
  exact hs.down ((critical_fixed_iff X5 Y5 K2 n n).mp (all_block_catalytic_X5_Y5 n)) hm

theorem fixed_fourteen_iff {d : ℕ} (K : Experiment 2 d) (hk : FaithfulAux K)
    (n m : ℕ) (hn : 1 ≤ n) :
    fixedBlocks X14 Y14 K n m ↔ m < n := by
  constructor
  · intro hf
    have hs := fixed_stable X14 Y14 K (fun i => (isFaithful_X14 i).2)
      (fun i => (isFaithful_Y14 i).2)
    by_contra! hge
    exact no_faithful_catalytic_X14_Y14 hn
      ((critical_aux_iff X14 Y14 n n).mpr ⟨d, K, hk, hs.down hf hge⟩)
  · intro hm
    exact exact_kron ((critical_yields n m hn).2.mpr hm) (exact_id K)

theorem faithful_fibers (n m : ℕ) (hn : 1 ≤ n) :
    (FaithfulCatalyticConvertible (expTensorPow X5 n) (expTensorPow Y5 m) ↔ m ≤ n) ∧
    (FaithfulCatalyticConvertible (expTensorPow X14 n) (expTensorPow Y14 m) ↔ m < n) := by
  rw [critical_aux_iff, critical_aux_iff]
  constructor
  · constructor
    · rintro ⟨d,K,hk,hf⟩
      exact five_ceiling n m hn K hk hf
    · exact fun h => ⟨2,K2,faithful_bit,(fixed_five_iff n m hn).mpr h⟩
  · constructor
    · rintro ⟨d,K,hk,hf⟩
      exact (fixed_fourteen_iff K hk n m hn).mp hf
    · exact fun h => ⟨2,K2,faithful_bit,(fixed_fourteen_iff K2 faithful_bit n m hn).mpr h⟩

theorem fixed_five_endpoint :
    IsGreatest (eventualRates (fixedBlocks X5 Y5 K2)) (1 : ℝ) := by
  constructor
  · refine ⟨zero_le_one, 1, fun n hn => ?_⟩
    rw [one_mul, Nat.floor_natCast]
    exact (fixed_five_iff n n hn).mpr le_rfl
  · intro r hr
    refine eventual_le_block_bound ?_ hr.2
    rintro _ ⟨n,m,hn,hf,rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), one_mul]
    exact_mod_cast (fixed_five_iff n m hn).mp hf

theorem fixed_fourteen_endpoint {d : ℕ} (K : Experiment 2 d) (hk : FaithfulAux K) :
    IsLUB (blockSlopes (fixedBlocks X14 Y14 K)) (1 : ℝ) ∧
    IsLUB (eventualRates (fixedBlocks X14 Y14 K)) (1 : ℝ) ∧
    ¬ EventuallyFloor (fixedBlocks X14 Y14 K) 1 :=
  pred_rate (fixed_stable X14 Y14 K (fun i => (isFaithful_X14 i).2)
    (fun i => (isFaithful_Y14 i).2)) (fixed_fourteen_iff K hk)

theorem same_yield_distinct_endpoints :
    (∀ n m : ℕ, 1 ≤ n → (plainBlocks X5 Y5 n m ↔ plainBlocks X14 Y14 n m)) ∧
    IsLUB (blockSlopes (plainBlocks X5 Y5)) (1 : ℝ) ∧
    IsLUB (blockSlopes (plainBlocks X14 Y14)) (1 : ℝ) ∧
    IsGreatest (eventualRates (fixedBlocks X5 Y5 K2)) (1 : ℝ) ∧
    (∀ d (K : Experiment 2 d), FaithfulAux K →
      IsLUB (eventualRates (fixedBlocks X14 Y14 K)) (1 : ℝ) ∧
      ¬ EventuallyFloor (fixedBlocks X14 Y14 K) 1) := by
  refine ⟨?_, ordinary_five, ordinary_fourteen, fixed_five_endpoint,
    fun _ K hK => (fixed_fourteen_endpoint K hK).2⟩
  intro n m hn
  exact (critical_yields n m hn).1.trans (critical_yields n m hn).2.symm

end QuantumCommon
