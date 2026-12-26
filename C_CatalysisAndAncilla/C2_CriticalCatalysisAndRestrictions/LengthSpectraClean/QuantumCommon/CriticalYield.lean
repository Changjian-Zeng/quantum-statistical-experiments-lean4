import QuantumCommon.CriticalBlocks
import QuantumCritical.CriticalDecoupling.DecouplingMaster

namespace QuantumCommon
open QuantumCritical

/-- The full feasible fiber follows by discarding output copies.
Only the target needs trace normalization in this step. -/
theorem critical_max_iff {h a b : ℕ} (X : Experiment h a) (Y : Experiment h b)
    (hy : ∀ i, (Y i).trace = 1) (n k : ℕ) :
    IsExactMaxYield X Y n k ↔ ∀ m, plainBlocks X Y n m ↔ m ≤ k := by
  constructor
  · rintro ⟨hk, ht⟩ m
    constructor
    · intro hm
      exact le_of_not_gt fun h => ht m h ((critical_plain_iff X Y n m).mpr hm)
    · intro h
      exact exact_trans ((critical_plain_iff X Y n k).mp hk) (discard_power Y hy h)
  · intro H
    exact ⟨(critical_plain_iff X Y n k).mpr ((H k).mpr le_rfl),
      fun m h hm => (not_le.mpr h) ((H m).mp ((critical_plain_iff X Y n m).mp hm))⟩

theorem critical_yields (n m : ℕ) (hn : 1 ≤ n) :
    (plainBlocks X5 Y5 n m ↔ m < n) ∧ (plainBlocks X14 Y14 n m ↔ m < n) := by
  have hp : m ≤ n - 1 ↔ m < n := by omega
  exact ⟨((critical_max_iff X5 Y5 (fun i => (isFaithful_Y5 i).2) n (n-1)).mp
    (exactMaxYield_X5_Y5 hn) m).trans hp,
    ((critical_max_iff X14 Y14 (fun i => (isFaithful_Y14 i).2) n (n-1)).mp
      (exactMaxYield_X14_Y14 hn) m).trans hp⟩

end QuantumCommon
