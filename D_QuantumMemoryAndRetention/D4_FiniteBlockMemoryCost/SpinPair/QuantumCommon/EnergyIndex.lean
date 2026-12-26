import QuantumCommon.Core

/-! Descending indices for a finite arithmetic progression of energies. -/
noncomputable section
namespace QuantumCommon

variable {E β t : ℝ} {m h : ℕ}

theorem energy_floor (hb : 0 < β) (hl : E + β * (m : ℝ) ≤ t)
    (hu : t < E + β * ((h : ℝ) + 1)) :
    m ≤ ⌊(t-E)/β⌋₊ ∧ ⌊(t-E)/β⌋₊ ≤ h := by
  have hq : (m : ℝ) ≤ (t-E)/β := (le_div_iff₀ hb).mpr (by linarith)
  refine ⟨Nat.le_floor hq, Nat.le_of_lt_succ ?_⟩
  apply (Nat.floor_lt ((Nat.cast_nonneg _).trans hq)).mpr
  rw [Nat.cast_succ, div_lt_iff₀ hb]
  linarith

def energyPick (hb : 0 < β) (hl : E + β * (m : ℝ) ≤ t)
    (hu : t < E + β * ((h : ℝ) + 1)) : Fin m ↪ Fin (h+1) where
  toFun i := ⟨⌊(t-E)/β⌋₊ - i.val, Nat.lt_succ_of_le
    ((Nat.sub_le _ _).trans (energy_floor hb hl hu).2)⟩
  inj' := by
    intro i j hij
    have he : ⌊(t-E)/β⌋₊ - i.val = ⌊(t-E)/β⌋₊ - j.val := congrArg Fin.val hij
    have hm := (energy_floor hb hl hu).1
    exact Fin.ext (by omega)

theorem energy_pick_val (hb : 0 < β) (hl : E + β * (m : ℝ) ≤ t)
    (hu : t < E + β * ((h : ℝ) + 1)) (i : Fin m) :
    (energyPick hb hl hu i).val = ⌊(t-E)/β⌋₊ - i.val := rfl

theorem energy_pick (hb : 0 < β) (hl : E + β * (m : ℝ) ≤ t)
    (hu : t < E + β * ((h : ℝ) + 1)) (i : Fin m) :
    t - β * (m : ℝ) < E + β * ((energyPick hb hl hu i).val : ℝ) ∧
    E + β * ((energyPick hb hl hu i).val : ℝ) ≤ t := by
  have hm := (energy_floor hb hl hu).1
  have hq : (m : ℝ) ≤ (t-E)/β := (le_div_iff₀ hb).mpr (by linarith)
  have h₁ := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((t-E)/β))
  have h₂ := (le_div_iff₀ hb).mp (Nat.floor_le ((Nat.cast_nonneg _).trans hq))
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [energy_pick_val, Nat.cast_sub (i.isLt.le.trans hm)]
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_left hi hb.le]
  · linarith only [h₂, mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) i.val)]

end QuantumCommon
