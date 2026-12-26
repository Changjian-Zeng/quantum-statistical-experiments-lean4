import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact arithmetic for a binary qubit experiment and a four-outcome
measurement on two copies. The last two outcomes correspond to the
symmetric and antisymmetric combinations of the two unequal words. -/
noncomputable section
namespace QuantumFlags

def w : ℝ := 4714 / 10000
def c : ℝ := 43566611 / 100000000
def eta : ℝ := 1 / 1000000

def pp : ℝ := 2 / 9 + w ^ 2
def pm : ℝ := 2 / 9 - w ^ 2
def qp : ℝ := 2 / 9 + c ^ 2
def qm : ℝ := 2 / 9 - c ^ 2

def P : Fin 4 → ℝ := ![4 / 9, 1 / 9, pp, pm]
def Q : Fin 4 → ℝ := ![1 / 9, 4 / 9, qp, qm]

theorem w_pos : 0 < w := by norm_num [w]
theorem c_pos : 0 < c := by norm_num [c]
theorem eta_pos : 0 < eta := by norm_num [eta]
theorem eta_lt_one : eta < 1 := by norm_num [eta]
theorem pp_pos : 0 < pp := by norm_num [pp, w]
theorem pm_pos : 0 < pm := by norm_num [pm, w]
theorem qp_pos : 0 < qp := by norm_num [qp, c]
theorem qm_pos : 0 < qm := by norm_num [qm, c]
theorem qp_lt_pp : qp < pp := by norm_num [pp, qp, w, c]
theorem pm_lt_qm : pm < qm := by norm_num [pm, qm, w, c]

/-- Leading principal minor and determinant of the first density matrix. -/
theorem rho_minors :
    (0 : ℝ) < 2 / 3 ∧ 0 < (2 / 3) * (1 / 3) - w ^ 2 := by norm_num [w]

/-- Leading principal minor and determinant after subtracting I/40. -/
theorem sigma_shift_minors :
    (0 : ℝ) < 1 / 3 - 1 / 40 ∧ 0 < (1 / 3 - 1 / 40) * (2 / 3 - 1 / 40) - c ^ 2 := by
  norm_num [c]

/-- The upper-right entry of the commutator is strictly positive. -/
theorem commutator_positive :
    0 < (2 / 3 * c + w * (2 / 3)) - (1 / 3 * w + c * (1 / 3)) := by
  norm_num [w, c]

theorem P_pos (i : Fin 4) : 0 < P i := by
  fin_cases i <;> norm_num [P, pp, pm, w]
theorem Q_pos (i : Fin 4) : 0 < Q i := by
  fin_cases i <;> norm_num [Q, qp, qm, c]

theorem P_sum : ∑ i, P i = 1 := by
  norm_num [P, pp, pm, w, Fin.sum_univ_succ]
theorem Q_sum : ∑ i, Q i = 1 := by
  norm_num [Q, qp, qm, c, Fin.sum_univ_succ]

theorem likelihood_bounds (i : Fin 4) : 1 / 8192 < P i / Q i ∧ P i / Q i ≤ 4 := by
  fin_cases i <;> norm_num [P, Q, pp, pm, qp, qm, w, c]

theorem pair_gain : 335 / 10000 < 2 * pp * (pp - qp) / (pp + qp) - 10 * pm := by
  norm_num [pp, pm, qp, w, c]

/-- The shared coherent perturbation breaks commutation of the flag outputs. -/
theorem flag_commutator_negative :
    -eta * (1 - eta) * (1 - 4 / 15) * (P 0 - Q 0) / 2 < 0 := by
  norm_num [eta, P, Q]

end QuantumFlags
