import NxLowBase
import NxSelectRecord

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q

scoped notation "PullLetter" => (fun {U Q : Type} [DecidableEq U] [DecidableEq Q] (u : U)
    (q : Q) => Matrix.single (Sum.inl u : U ⊕ Q) (Sum.inr q : U ⊕ Q) (1:ℂ))
scoped notation "LowPick" => (fun {m : ℕ} {U Q : Type} [DecidableEq U] [DecidableEq Q]
    (u : U) (S : Finset (Fin m)) (z : S → Q) =>
    SlotTensor (OnSet S (fun j => PullLetter u (z j))))

omit [Fintype U] [Fintype Q] in
theorem low_pick_slot (u : U) (S : Sx) (z : S → Q) :
    LowPick u S z = slotEmbed S (single (fun _ => Sum.inl u) (fun j => Sum.inr (z j)) 1) := by
  exact (low_product S (fun j => PullLetter u (z j))).trans
    (congrArg (slotEmbed S) (low_tensor_single (fun _ => Sum.inl u) (fun j => Sum.inr (z j))))

theorem low_diag (U Q : Type) [Fintype Q] [DecidableEq U] [DecidableEq Q] (x y : U ⊕ Q) :
    ∑ q : Q, single (Sum.inr q) (Sum.inr q) (1:ℂ) x y = (1-FloorP U Q) x y := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp [Matrix.single_apply,Matrix.one_apply,ite_and]

theorem low_diag_tensor (U Q : Type) [Fintype Q] [DecidableEq U] [DecidableEq Q]
    (S : Sx) :
    (∑ z : S → Q, single (fun j => Sum.inr (z j)) (fun j => Sum.inr (z j)) (1:ℂ)) =
      OccupTensor (fun _ : ↥S => 1 - FloorP U Q) := by
  ext x y
  rw [Matrix.sum_apply]
  simp_rw [← low_tensor_single]
  simp only [of_apply,← low_diag,Fintype.prod_sum]

end NoncommutingTargetRates
