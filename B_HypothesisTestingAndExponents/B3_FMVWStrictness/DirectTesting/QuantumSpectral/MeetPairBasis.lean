import QuantumSpectral.MeetPairData
import QuantumSpectral.MeetShortStates

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private def base : ℂ := (Real.sqrt (1/2) : ℝ)
private theorem base_sq : base ^ 2 = 1/2 := by
  unfold base
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num
private theorem base_star : (starRingEnd ℂ) base = base := by simp [base]
private def vals : Fin 4 → ℝ := ![20/33,5/33,8/33,0]

private def L : Space 4 := !![base, base, 0, 0; 0, 0, 1, 0; base, -base, 0, 0; 0,0,0,1]
private def R : Space 4 := !![0, 0, 1, 0; base, base, 0, 0; 0,0,0,1; base, -base, 0, 0]

private theorem L_unit : Lᴴ * L = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L,Matrix.mul_apply,Fin.sum_univ_succ,base_star] <;>
    ring_nf <;> norm_num [base_sq]

private theorem L_diag : shortP = L * diagonal (fun i => (vals i : ℂ)) * Lᴴ := by
  have t : shortP * L = L * diagonal (fun i => (vals i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L,shortP,vals,Matrix.mul_apply,diagonal_apply,Fin.sum_univ_succ] <;> ring
  rw [← t, Matrix.mul_assoc,mul_eq_one_comm.mp L_unit, Matrix.mul_one]

private theorem R_unit : Rᴴ * R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R,Matrix.mul_apply,Fin.sum_univ_succ,base_star] <;>
    ring_nf <;> norm_num [base_sq]

private theorem R_diag : shortQ = R * diagonal (fun i => (vals i : ℂ)) * Rᴴ := by
  have t : shortQ * R = R * diagonal (fun i => (vals i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R,shortQ,vals,Matrix.mul_apply,diagonal_apply,Fin.sum_univ_succ] <;> ring
  rw [← t, Matrix.mul_assoc,mul_eq_one_comm.mp R_unit, Matrix.mul_one]

private theorem compressL (f : Fin 4 → ℝ) :
    shortJ * (L * diagonal (fun i => (f i : ℂ)) * Lᴴ) * shortJ =
      shortDiag ((f 0 + f 1)/2) (f 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] <;>
    simp [shortJ,shortDiag,L,base_star]
  ring_nf
  rw [base_sq]
  ring

theorem meet_pair_left (h : ℝ) :
    shortJ * matPosRpow shortP (-h) * shortJ = shortDiag (shortU h) (shortV h) := by
  rw [matPosRpow_eq_of_unitary_diag shortP_flat.1.isHermitian L_unit
    (mul_eq_one_comm.mp L_unit) vals L_diag,compressL]
  norm_num [vals,shortU,shortV]

private theorem compressR (f : Fin 4 → ℝ) :
    shortJ * (R * diagonal (fun i => (f i : ℂ)) * Rᴴ) * shortJ =
      shortDiag (f 2) ((f 0 + f 1)/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] <;>
    simp [shortJ,shortDiag,R,base_star]
  ring_nf
  rw [base_sq]
  ring

theorem meet_pair_right (h : ℝ) :
    shortJ * matPosRpow shortQ (-h) * shortJ = shortDiag (shortV h) (shortU h) := by
  rw [matPosRpow_eq_of_unitary_diag shortQ_flat.1.isHermitian R_unit
    (mul_eq_one_comm.mp R_unit) vals R_diag,compressR]
  norm_num [vals,shortU,shortV]

end QuantumSpectral

#print axioms QuantumSpectral.meet_pair_left
#print axioms QuantumSpectral.meet_pair_right
