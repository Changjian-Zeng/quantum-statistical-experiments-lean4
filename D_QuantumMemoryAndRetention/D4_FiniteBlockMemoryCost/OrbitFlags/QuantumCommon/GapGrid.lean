import Mathlib.Analysis.SpecialFunctions.Complex.Log
import QuantumCommon.GapBand

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

def gridArg (U b : ℕ) : ℝ := 2 * Real.pi * b / U

theorem gap_phase_pow (x : ℝ) (n : ℕ) :
    (gapPhase x)^n = gapPhase ((n:ℝ) * x) := by
  unfold gapPhase
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem grid_orthogonal {U : ℕ} {r : ℤ} (hr : r ≠ 0) (hu : |r| < (U:ℤ)) :
    ∑ b ∈ Finset.range U, gapPhase ((r:ℝ)*gridArg U b) = 0 := by
  have hU : 0 < U := by have := abs_nonneg r; omega
  let z := gapPhase ((r:ℝ) * (2*Real.pi/U))
  have hh (b : ℕ) : gapPhase ((r:ℝ) * gridArg U b) = z ^ b := by
    unfold z gridArg
    rw [gap_phase_pow]
    congr 1
    ring
  have he : z ^ U = 1 := by
    unfold z
    rw [gap_phase_pow,show (U:ℝ)*((r:ℝ)*(2*Real.pi/U)) = (r:ℝ)*(2*Real.pi) by
      field_simp]
    unfold gapPhase
    push_cast
    rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  have hne : z ≠ 1 := by
    intro h
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp h
    push_cast at hm
    have hh : (r:ℂ) = (m:ℂ)*U := by
      have hi := mul_right_cancel₀ Complex.I_ne_zero
        (show ((r:ℂ)*(2*Real.pi/U))*Complex.I = ((m:ℂ)*(2*Real.pi))*Complex.I by
          rw [hm]; ring)
      have hu' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp at hi
      simpa only [mul_comm] using hi
    have he' : r = m*(U:ℤ) := by exact_mod_cast hh
    have hn : m ≠ 0 := by intro h; simp [h] at he'; contradiction
    rw [he', abs_mul,abs_of_nonneg (Int.natCast_nonneg U)] at hu
    exact hu.not_ge (le_mul_of_one_le_left (Int.natCast_nonneg _) (by have := abs_pos.mpr hn; omega))
  simp_rw [hh]
  have h := geom_sum_mul z U
  rw [he,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

end QuantumCommon
