import QuantumSpectral.DominanceOrder
import QuantumSpectral.TrialPowers
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Tactic.FinCases

/-! A compact family of positive rank-one matrices with trace two,
and a trace-one target obtained at the center of the disk. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

def phaseState (z : ℂ) : Space 2 :=
  vecMulVec ![1,z] (star ![1,z])

def phaseFamily (z : Circle) : Space 2 := phaseState z

theorem phase_positive (z : ℂ) : (phaseState z).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem phase_continuous : Continuous phaseFamily := by
  have coe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseFamily, phaseState, vecMulVec_apply] <;> fun_prop

theorem phase_trace (z : Circle) : (phaseFamily z).trace = 2 := by
  simp only [phaseFamily, phaseState, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    vecMulVec_apply, Pi.star_apply]
  simp [RCLike.star_def, Complex.mul_conj', one_add_one_eq_two]

theorem phase_center_trace : (phaseState 0).trace = 1 := by
  simp only [phaseState, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    vecMulVec_apply, Pi.star_apply]
  simp

def phaseWeight (n : ℕ) (i : Fin (2^n)) : ℕ :=
  ∑ j, (tupleEquivPow 2 n i j).val

theorem phase_weight_le (n : ℕ) (i : Fin (2^n)) : phaseWeight n i ≤ n := by
  have h : ∀ j, (tupleEquivPow 2 n i j).val ≤ 1 := fun j =>
    Nat.le_of_lt_succ (tupleEquivPow 2 n i j).isLt
  simpa [phaseWeight] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

def phaseVector (n : ℕ) (z : ℂ) : Fin (2^n) → ℂ := fun i => z ^ phaseWeight n i

theorem phase_tensor (n : ℕ) (z : ℂ) : matTensorPow (phaseState z) n =
    vecMulVec (phaseVector n z) (star (phaseVector n z)) := by
  have entry (i : Fin 2) : ![1,z] i = z ^ i.val := by fin_cases i <;> simp
  ext i j
  obtain ⟨x,rfl⟩ := (tupleEquivPow 2 n).symm.surjective i
  obtain ⟨y,rfl⟩ := (tupleEquivPow 2 n).symm.surjective j
  rw [matTensorPow_apply_tuple]
  simp only [phaseState, vecMulVec_apply, Pi.star_apply, entry, phaseVector, phaseWeight,
    Equiv.apply_symm_apply, Finset.prod_mul_distrib, ← star_prod, Finset.prod_pow_eq_pow_sum]

end QuantumSpectral
