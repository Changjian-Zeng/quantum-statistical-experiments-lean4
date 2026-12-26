import QuantumSpectral.GroupWords
import Mathlib.Data.Fintype.Perm

/-! Averaging over simultaneous permutations preserves every tensor evaluation. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality

variable {m n : ℕ}

private def moveIndex (m : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m^n)) :=
  (tupleEquivPow m n).trans ((Equiv.piCongrLeft' (fun _ => Fin m) π).symm.trans
    (tupleEquivPow m n).symm)

private theorem move_tuple (π : Equiv.Perm (Fin n)) (x : Fin n → Fin m) :
    moveIndex m π ((tupleEquivPow m n).symm x) = (tupleEquivPow m n).symm (x ∘ π) := by
  simp only [moveIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
  congr 1
  funext j
  simp [Equiv.piCongrLeft']

private theorem eval_moved (X : Space (m^n)) (Z : Space m) (π : Equiv.Perm (Fin n)) :
    evalWord n (X.submatrix (moveIndex m π) (moveIndex m π)) Z = evalWord n X Z := by
  let e := moveIndex m π
  have fix : (matTensorPow Z n).submatrix e e = matTensorPow Z n := by
    ext i j
    obtain ⟨x, rfl⟩ := (tupleEquivPow m n).symm.surjective i
    obtain ⟨y, rfl⟩ := (tupleEquivPow m n).symm.surjective j
    simp only [submatrix_apply, e, move_tuple]
    exact matTensorPow_mem_symSubalg Z n π x y
  rw [evalWord, evalWord, conjTranspose_submatrix]
  conv_lhs => arg 1; rhs; rw [← fix]
  rw [submatrix_mul_equiv]
  exact Equiv.sum_comp e (fun i => (Xᴴ * matTensorPow Z n) i i)

theorem sym_lift (X : Space (m^n)) :
    ∃ Y : Space (m^n), Y ∈ symSubalg m n ∧ ∀ Z : Space m, evalWord n Y Z = evalWord n X Z := by
  let A := fun π : Equiv.Perm (Fin n) => X.submatrix (moveIndex m π) (moveIndex m π)
  let N := Fintype.card (Equiv.Perm (Fin n))
  have p : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have symm : (∑ π, A π) ∈ symSubalg m n := by
    intro τ x y
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
    simp only [A, submatrix_apply, move_tuple]
    rfl
  refine ⟨_, (isUnitalStarSubalg_symSubalg m n).smul_mem (N : ℂ)⁻¹ symm, ?_⟩
  intro Z
  have move (π : Equiv.Perm (Fin n)) :
      ((A π)ᴴ * matTensorPow Z n).trace = evalWord n X Z := eval_moved X Z π
  rw [evalWord, conjTranspose_smul, conjTranspose_sum, Matrix.smul_mul, Finset.sum_mul,
    trace_smul, trace_sum]
  simp only [move, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    star_inv₀, star_natCast]
  exact inv_mul_cancel_left₀ p _

end QuantumSpectral
