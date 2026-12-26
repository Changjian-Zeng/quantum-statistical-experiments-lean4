import QuantumCommon.CriticalYield

namespace QuantumCommon
open QuantumCritical

/-- Strict loss of one copy excludes the endpoint at every positive length. -/
theorem pred_floor_iff {F : ℕ → ℕ → Prop}
    (cut : ∀ n m, 1 ≤ n → (F n m ↔ m < n)) (r : ℝ) :
    EventuallyFloor F r ↔ r < 1 := by
  constructor
  · rintro ⟨N,h⟩
    have hlt := (cut (N+1) _ (by omega)).mp (h (N+1) (by omega))
    by_contra! hge
    have hl : (N+1 : ℕ) ≤ ⌊r * ((N+1 : ℕ) : ℝ)⌋₊ := by
      apply Nat.le_floor
      exact le_mul_of_one_le_left (by positivity) hge
    exact hlt.not_ge hl
  · intro hr
    refine ⟨1, fun n hn => (cut n _ hn).mpr ?_⟩
    by_contra! h
    have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hr0 : 0 ≤ r * n := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at h
      omega
    exact (mul_lt_of_lt_one_left hpos hr).not_ge
      ((Nat.le_floor_iff hr0).mp h)

theorem pred_rate {F : ℕ → ℕ → Prop} (st : BlockStable F)
    (cut : ∀ n m, 1 ≤ n → (F n m ↔ m < n)) :
    IsLUB (blockSlopes F) (1 : ℝ) ∧
      IsLUB (eventualRates F) (1 : ℝ) ∧ ¬ EventuallyFloor F 1 := by
  have hb : IsLUB (blockSlopes F) (1 : ℝ) :=
    (block_limit_iff st).mpr ⟨zero_le_one, fun r _ hr => (pred_floor_iff cut r).mpr hr,
      fun r hr h => hr.not_ge ((pred_floor_iff cut r).mp h).le⟩
  exact ⟨hb, (block_lub_iff st).mp hb, fun h => lt_irrefl _ ((pred_floor_iff cut 1).mp h)⟩

theorem ordinary_five : IsLUB (blockSlopes (plainBlocks X5 Y5)) (1 : ℝ) :=
  (pred_rate (plain_stable X5 Y5 (fun i => (isFaithful_X5 i).2) (fun i => (isFaithful_Y5 i).2))
    (fun n m h => (critical_yields n m h).1)).1

theorem ordinary_fourteen : IsLUB (blockSlopes (plainBlocks X14 Y14)) (1 : ℝ) :=
  (pred_rate (plain_stable X14 Y14 (fun i => (isFaithful_X14 i).2) (fun i => (isFaithful_Y14 i).2))
    (fun n m h => (critical_yields n m h).2)).1

theorem ordinary_critical_cut (r : ℝ) :
    (EventuallyFloor (plainBlocks X5 Y5) r ↔ r < 1) ∧
    (EventuallyFloor (plainBlocks X14 Y14) r ↔ r < 1) :=
  ⟨pred_floor_iff (fun n m h => (critical_yields n m h).1) r,
   pred_floor_iff (fun n m h => (critical_yields n m h).2) r⟩

end QuantumCommon
