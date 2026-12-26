import QuantumCommon.EnergyIndex

/-! A common number of selected coordinates for all thresholds in an interval. -/
namespace QuantumCommon

variable {E β t w K z H : ℝ} {h : ℕ}

theorem energy_count (hw : 1 ≤ w) :
    0 < ⌊w⌋₊ ∧ w / 2 ≤ (⌊w⌋₊ : ℝ) ∧ (⌊w⌋₊ : ℝ) ≤ w := by
  have hm : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hw)
  have h₁ : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hm
  exact ⟨hm, by linarith [Nat.lt_floor_add_one w], Nat.floor_le (zero_le_one.trans hw)⟩

theorem energy_window (hw : 1 ≤ w) (hb : 0 < β) (hk : β ≤ K)
    (hl : E + β * (⌊w⌋₊ : ℝ) ≤ t) (hu : t < E + β * ((h : ℝ) + 1))
    (i : Fin ⌊w⌋₊) :
    E + β * ((energyPick hb hl hu i).val : ℝ) ∈ Set.Icc (t - K*w) t := by
  have hle := mul_le_mul hk (energy_count hw).2.2 (Nat.cast_nonneg _) (hb.le.trans hk)
  have hi := energy_pick hb hl hu i
  exact ⟨(sub_le_sub_left hle t).trans hi.1.le, hi.2⟩

theorem energy_grid {T : Type} (t : T → ℝ) (ht : ∀ q, z-H ≤ t q ∧ t q ≤ z)
    (hw : 1 ≤ w) (hb : 0 < β) (hk : β ≤ K)
    (hl : E + β * (⌊w⌋₊ : ℝ) ≤ z-H) (hu : z < E + β * ((h : ℝ) + 1)) :
    ∃ U : T → (Fin ⌊w⌋₊ ↪ Fin (h+1)),
      ∀ q i, E + β * ((U q i).val : ℝ) ∈ Set.Icc (t q - K*w) (t q) := by
  exact ⟨fun q => energyPick hb (hl.trans (ht q).1) ((ht q).2.trans_lt hu),
    fun q => energy_window hw hb hk (hl.trans (ht q).1) ((ht q).2.trans_lt hu)⟩

end QuantumCommon
