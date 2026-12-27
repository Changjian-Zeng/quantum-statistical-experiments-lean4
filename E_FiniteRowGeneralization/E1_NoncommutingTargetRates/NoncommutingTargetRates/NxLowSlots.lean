import NxLowGram

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q

omit [Fintype U] [Fintype Q] in
theorem low_p_col (u : U) (x : U ⊕ Q) :
    P x (.inl u) = if x = .inl u then 1 else 0 := by
  cases x <;> simp [Matrix.one_apply]

theorem low_p_fix (u : U) (q : Q) : P * PullLetter u q = PullLetter u q := by
  ext x y
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,low_p_col u]
  split_ifs <;> simp_all

theorem low_overlap (u : U) {S t : Sx} (h : ¬ Disjoint S t) (z : S → Q) :
    OccupQ P t * LowPick u S z = 0 := by
  obtain ⟨j,hj,ht⟩ := not_disjoint_iff.mp h
  let A := fun i : Fin m => if i ∈ t then 1-P else 1
  let B := OnSet S (fun k => PullLetter u (z k))
  have he : A j * B j = 0 := by
    dsimp only [A,B]
    rw [ite_eq_left ht,dite_eq_left hj,Matrix.sub_mul,Matrix.one_mul,low_p_fix,sub_self]
  change SlotTensor A * SlotTensor B = 0
  rw [slot_tensor_mul]
  ext x y
  exact prod_eq_zero (mem_univ j) (by change (A j * B j) _ _ = _; rw [he,Matrix.zero_apply])

theorem low_fixed (u : U) {V : Sq (U ⊕ Q)} (hv : V*P=P) (q : Q) :
    V * PullLetter u q = PullLetter u q := by
  calc
    _ = V * (P * PullLetter u q) := by rw [low_p_fix]
    _ = _ := by rw [← Matrix.mul_assoc,hv,low_p_fix]

end NoncommutingTargetRates
