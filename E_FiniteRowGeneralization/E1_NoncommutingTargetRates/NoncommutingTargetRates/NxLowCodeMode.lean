import NxLowMap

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


theorem low_code_fix (u : U) (S : Sx) (z : S → Q) :
    Tens m P * LowPick u S z * Occup P S = LowPick u S z * Occup P S := by
  let A := OnSet S (fun j => PullLetter u (z j))
  let B := fun j : Fin m => if j ∈ S then (1 : Sq (U ⊕ Q)) - P else P
  change SlotTensor (fun _ : Fin m => P) * SlotTensor A * SlotTensor B =
    SlotTensor A * SlotTensor B
  rw [slot_tensor_mul,slot_tensor_mul,slot_tensor_mul]
  congr 1
  funext j
  by_cases hj : j ∈ S
  · simp only [A,dite_eq_left hj,low_p_fix]
  simp only [A,B,dite_eq_right hj,ite_eq_right hj,Matrix.mul_one,Matrix.one_mul,floor_p_idem]

omit [Fintype U] [Fintype Q] in
theorem low_code_mode_hit (w : W) (j : Fin m) (x : U ⊕ Q) :
    (if j ∈ sparseMask w then 1 - P else P) x (w j) =
      if x = w j then 1 else 0 := by
  cases hw : w j <;> cases x <;> simp [sparseMask_mem,hw,Matrix.one_apply]

omit [Fintype U] [Fintype Q] in
theorem low_code_mode (S : Sx) (x w : W) :
    Occup P S x w = if sparseMask w = S then (1:Sq W) x w else 0 := by
  by_cases he : sparseMask w = S
  · subst S
    rw [ite_eq_left rfl]
    have hh (j : Fin m) :=
      (low_code_mode_hit w j (x j)).trans (Matrix.one_apply (α := ℂ)).symm
    simp only [of_apply,hh]
    exact congrArg (fun A : Sq W => A x w) (occup_tensor_one (D := Fin m) (J := U ⊕ Q))
  rw [ite_eq_right he]
  have ht : ∃ j, ¬ (j ∈ sparseMask w ↔ j ∈ S) := by
    by_contra! h
    exact he (Finset.ext h)
  obtain ⟨j,hj⟩ := ht
  apply prod_eq_zero (mem_univ j)
  dsimp only
  by_cases hs : j ∈ S <;> cases hw : w j <;> cases hx : x j <;>
    simp [sparseMask_mem,hs,hw,Matrix.one_apply] at hj ⊢

theorem low_code_entry (u : U) (S : Sx) (z : S → Q) (x w : W) :
    (LowPick u S z * Occup P S) x w =
      if sparseMask w = S then LowPick u S z x w else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [low_code_mode]
  by_cases he : sparseMask w = S <;> simp [he,Matrix.one_apply,mul_ite]

end NoncommutingTargetRates
