import QuantumSpectral.TensorConcat
import QuantumSpectral.TraceSum
import Mathlib.Data.Fintype.Perm

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ}

private noncomputable def permuteCopies (m : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m^n)) :=
  (tupleEquivPow m n).trans ((Equiv.piCongrLeft' (fun _ => Fin m) π).symm.trans
    (tupleEquivPow m n).symm)

private theorem permute_copies_tuple (π : Equiv.Perm (Fin n)) (x : Fin n → Fin m) :
    permuteCopies m π ((tupleEquivPow m n).symm x) =
      (tupleEquivPow m n).symm (x ∘ π) := by
  simp only [permuteCopies, Equiv.trans_apply, Equiv.apply_symm_apply]
  congr 1
  funext j
  simp [Equiv.piCongrLeft']

/-- Permutation averaging preserves positivity and every trace pairing
with a permutation-invariant matrix, including the trace itself. -/
theorem sym_positive {X : Space (m^n)} (h : X.PosSemidef) :
    ∃ Y : Space (m^n), Y.PosSemidef ∧ Y ∈ symSubalg m n ∧ Y.trace = X.trace ∧
      ∀ Z : Space (m^n), Z ∈ symSubalg m n → (Y*Z).trace = (X*Z).trace := by
  let A := fun π : Equiv.Perm (Fin n) => X.submatrix (permuteCopies m π) (permuteCopies m π)
  let N := Fintype.card (Equiv.Perm (Fin n))
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Y := (N:ℝ)⁻¹ • ∑ π, A π
  have py : Y.PosSemidef :=
    (sum_psd A (fun π => h.submatrix (permuteCopies m π))).smul (inv_pos.mpr pos).le
  have inv : Y ∈ symSubalg m n := by
    intro τ x y
    simp only [Y, Matrix.smul_apply, Matrix.sum_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
    simp only [A, submatrix_apply, permute_copies_tuple]
    rfl
  have law (Z : Space (m^n)) (hz : Z ∈ symSubalg m n) :
      (Y*Z).trace = (X*Z).trace := by
    have pairing (π : Equiv.Perm (Fin n)) : (A π * Z).trace = (X*Z).trace := by
      let e := permuteCopies m π
      have fix : Z.submatrix e e = Z := by
        ext i j
        obtain ⟨x,rfl⟩ := (tupleEquivPow m n).symm.surjective i
        obtain ⟨y,rfl⟩ := (tupleEquivPow m n).symm.surjective j
        simp only [submatrix_apply, e, permute_copies_tuple]
        exact hz π x y
      change (X.submatrix e e * Z).trace = _
      conv_lhs => arg 1; rhs; rw [← fix]
      rw [submatrix_mul_equiv]
      exact Equiv.sum_comp e (fun i => (X*Z) i i)
    unfold Y
    rw [Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum]
    simp only [pairing, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)) _
  exact ⟨Y,py,inv,by simpa using law 1 (isUnitalStarSubalg_symSubalg m n).one_mem,law⟩

end QuantumSpectral
