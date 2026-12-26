import QuantumCommon.SpinCGRows
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The two spin coupling maps are complementary isometries. -/
namespace QuantumCommon
open Matrix

private theorem cg_columns (n : ℕ) :
    fromRows (spinCGJ n)ᴴ (spinCGK n)ᴴ * fromCols (spinCGJ n) (spinCGK n) = 1 := by
  have e : Fintype.card (Fin 2 × Fin (n+2)) =
      Fintype.card (Fin (n+3) ⊕ Fin (n+1)) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  apply (Matrix.fromCols_mul_fromRows_eq_one_comm (Fintype.equivOfCardEq e) _ _ _ _).mp
  rw [Matrix.fromCols_mul_fromRows, spin_cg_full]

theorem spin_cg_j_unit (n : ℕ) : (spinCGJ n)ᴴ * spinCGJ n = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun M => M (.inl i) (.inl j)) (cg_columns n)

theorem spin_cg_k_unit (n : ℕ) : (spinCGK n)ᴴ * spinCGK n = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun M => M (.inr i) (.inr j)) (cg_columns n)

theorem spin_cg_cross (n : ℕ) : (spinCGJ n)ᴴ * spinCGK n = 0 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun M => M (.inl i) (.inr j)) (cg_columns n)

end QuantumCommon

