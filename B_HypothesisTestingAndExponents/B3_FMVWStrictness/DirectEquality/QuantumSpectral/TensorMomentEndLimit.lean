import QuantumSpectral.TensorMomentSize
import QuantumSpectral.SplitTestMonotone

/-! A one-sided approximation of the terminal operator value.
The bound uses the same reference for every interior parameter. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M : Space d} {h : ℝ}

theorem moment_end_bound (pg : G.PosSemidef) (g : G ≤ 1) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (r : ℝ) (hi : h ∈ Ioo (0:ℝ) 1) :
    r - Real.log (opNorm (tilt G M 1)) - (1-h)*(r+Real.log d) ≤
      h*r - Real.log (schattenNorm (tilt G M h) (1/(1-h))) := by
  have hp := one_div_pos.mpr (sub_pos.mpr hi.2)
  have pt := tilt_psd pg hm.1 h
  have sp := moment_psd_norm_pos pt hp (tilt_moment_pos pg hm sup h hp)
  have dim : (0:ℝ) < d := by
    by_contra! le
    have zero : d = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le)
    subst d
    have u := hm.2
    simp [Matrix.trace] at u
  have bp := split_op_pos (tilt_psd pg hm.1 1) (tilt_ne_zero pg hm sup 1)
  have small := (moment_norm_bound pt hp).trans
    (mul_le_mul_of_nonneg_left (split_tilt_mono pg hm.1 g hi)
      (Real.rpow_nonneg dim.le _))
  have l := Real.log_le_log sp small
  rw [Real.log_mul (Real.rpow_pos_of_pos dim _).ne' bp.ne',Real.log_rpow dim,one_div_one_div] at l
  linarith only [l]

end QuantumSpectral

#print axioms QuantumSpectral.moment_end_bound
