import QuantumCommon.AnglePolynomial
import QuantumCommon.Core
import Mathlib.Data.Nat.Choose.Basic

noncomputable section

namespace QuantumCommon

def spinEntry (c s : ℝ) (h i j : ℕ) : ℝ :=
  Real.sqrt ((h.choose j : ℝ) / (h.choose i : ℝ)) * spinCoeff c s h j i

theorem spin_entry_pos {c s : ℝ} {h i j : ℕ} (hi : i ≤ h) (hj : j ≤ h)
    (hp : 0 < spinCoeff c s h j i) : 0 < spinEntry c s h i j :=
  mul_pos (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.choose_pos hj)
    (by exact_mod_cast Nat.choose_pos hi))) hp

def spinMatrix (c s : ℝ) (h : ℕ) : Matrix (Fin (h + 1)) (Fin (h + 1)) ℂ :=
  Matrix.of fun i j => (spinEntry c s h i j : ℂ)

end QuantumCommon
