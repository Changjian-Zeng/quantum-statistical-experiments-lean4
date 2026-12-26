import QuantumCommon.RepairBlock
import QuantumCommon.Perturb

/-! An explicit sufficient perturbation radius for spending one extra copy. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

private theorem survival_floor (x : ℝ) (hx' : x ≤ 1) (m : ℕ) :
    1 - (m:ℝ) * x ≤ (1-x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx')
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

/-- The window is allowed to shrink with the desired number of exact copies. -/
theorem flag_weight_bound (p c e : ℝ) (m : ℕ) (hp : 0 < p) (hc : 1 < c) (he : 0 ≤ e)
    (hw : e ≤ p / (p + (m:ℝ)*(c-1))) :
    1 - (1-e)*p ≤ (1-repairDelta c e)^m := by
  have hδ := repairDelta_range c e hc he
  apply le_trans _ (survival_floor _ hδ.2.le m)
  have h : 0 ≤ e*(c-1) := mul_nonneg he (sub_nonneg.mpr hc.le)
  have hle : repairDelta c e ≤ e*(c-1) := by
    unfold repairDelta
    apply div_le_self h
    linarith
  have hmc := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hc.le)
  have hweight := (le_div_iff₀ (by linarith : 0 < p+(m:ℝ)*(c-1))).mp hw
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) m)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem repair_window (B A E : Matrix ι ι ℂ) (c p : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hc : 1 < c) (hdom : LoewnerLE A ((c : ℂ) • B))
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hA : (E*A).trace = 0) (hB : (E*B).trace = (p:ℂ))
    (hp : 0 < p) (hp' : p ≤ 1)
    (m : ℕ) (e : ℝ) (he : 0 ≤ e) (hw : e ≤ p / (p + (m:ℝ)*(c-1))) :
    plainBlocks ![repairPerturb B A e,A] ![B,A] (m+1) m := by
  have hmc := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hc.le)
  have he' : e ≤ 1 := hw.trans ((div_le_one (by linarith)).mpr (by linarith))
  exact flagged_block B A E c p e m hb ha hc hdom hE hEc hA hB hp hp' he he'
    (flag_weight_bound p c e m hp hc he hw)

end QuantumCommon
