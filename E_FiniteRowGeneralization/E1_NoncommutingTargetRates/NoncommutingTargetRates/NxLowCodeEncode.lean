import NxLowCodePick

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
local notation "R" => Register m l Q
local notation "Sp" => Sparse m l U Q


theorem low_code_in (u : U) (v : W × R) (y : W) (hy : (sparseMask y).card ≤ l) :
    SelectEncode Q m l u v y =
      if v = manyIn Q (sparseEncode u (⟨y,hy⟩ : Sp)) then 1 else 0 := by
  dsimp only
  rw [Matrix.mul_apply,sum_eq_single (⟨y,hy⟩ : Sp)]
  · simp
  · intro j _ hj
    have he : y ≠ j.val := fun e => hj (Subtype.ext e.symm)
    simp [he]
  simp

theorem low_code_out (u : U) (v : W × R) (y : W) (hy : l < (sparseMask y).card) :
    SelectEncode Q m l u v y = 0 := by
  dsimp only
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  have he : y ≠ j.val := fun e => hy.not_ge (e.symm ▸ j.property)
  simp [he]

theorem low_code_select (u : U) (S : Sx) (hl : S.card ≤ l) (z : ↥S → Q) :
    LowPick u S z * Occup P S =
      (SelectEncode Q m l u).submatrix (fun x => (x,(⟨⟨S,hl⟩,z⟩ : R))) id := by
  ext x y
  rw [submatrix_apply,id_eq,low_code_entry]
  by_cases hy : (sparseMask y).card ≤ l
  · rw [low_code_in u _ y hy]
    by_cases he : sparseMask y = S
    · subst S
      rw [ite_eq_left rfl,low_code_pick u x y hy]
    have hx : (x,(⟨⟨S,hl⟩,z⟩ : R)) ≠ manyIn Q (sparseEncode u (⟨y,hy⟩ : Sp)) :=
      fun h => he (congrArg (fun v : W × R => v.2.1.val) h).symm
    rw [ite_eq_right he,ite_eq_right hx]
  have he : sparseMask y ≠ S := fun e => hy (e.symm ▸ hl)
  rw [ite_eq_right he,low_code_out u _ y (lt_of_not_ge hy)]

end NoncommutingTargetRates
