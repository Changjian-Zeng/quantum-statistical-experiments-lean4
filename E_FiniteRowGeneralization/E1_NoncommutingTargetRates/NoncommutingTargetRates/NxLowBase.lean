import NxSelectBase
import NxUpGood

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q

scoped notation "OnSet" => (fun {m : ℕ} {D : Type} [DecidableEq D]
    (S : Finset (Fin m)) (A : S → Sq D) (j : Fin m) =>
    dite (j ∈ S) (fun hj => A (Subtype.mk j hj)) (fun _ => (1:Sq D)))

omit [Fintype D] in
theorem low_product (S : Sx) (A : (↥S) → Sq D) :
    SlotTensor (OnSet S A) = slotEmbed S (OccupTensor A) := by
  ext x y
  rw [degree_embed]
  dsimp only [of_apply,Function.comp_apply]
  rw [← prod_mul_prod_compl S]
  congr 1
  · rw [← S.prod_attach]
    exact prod_congr rfl fun i _ => by rw [dite_eq_left i.property]
  exact prod_congr rfl fun i hi => by rw [dite_eq_right (mem_compl.mp hi),Matrix.one_apply]

omit [Fintype D] in
theorem low_tensor_single {I : Type} [Fintype I] [DecidableEq I] (x y : I → D) :
    OccupTensor (fun j => single (x j) (y j) (1:ℂ)) = single x y 1 := by
  ext a b
  by_cases h : x = a ∧ y = b
  · simp [h.1,h.2]
  rw [Matrix.single_apply,ite_eq_right h]
  have he : ∃ j, ¬(x j = a j ∧ y j = b j) := by
    by_contra! hh
    exact h ⟨funext fun i => (hh i).1,funext fun i => (hh i).2⟩
  obtain ⟨j,hj⟩ := he
  exact prod_eq_zero (mem_univ j) (by simp [hj])

end NoncommutingTargetRates
