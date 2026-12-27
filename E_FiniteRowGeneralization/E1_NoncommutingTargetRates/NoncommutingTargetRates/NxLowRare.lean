import NxLowSlots
import LocalPolynomialInterpolation

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
open LocalPolynomialInterpolation

theorem low_pick_rare (u : U) {V : Sq (U ⊕ Q)} (hv : V*P=P) (hi : V*V=V)
    (S : Sx) (z : S → Q) (l : ℕ) :
    RareProj V m l * LowPick u S z * RareProj V m l = LowPick u S z * RareProj V m l := by
  let A := OnSet S (fun i => PullLetter u (z i))
  have hh : rareSpace V m l ≤
      (rareSpace V m l).comap (SlotTensor A).mulVecLin := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    let B := fun j => if j ∈ t then (1:Sq (U ⊕ Q)) else V
    have h : ∀ j ∉ t, V * (A j * B j) = A j * B j := by
      intro j hj
      rw [← Matrix.mul_assoc]
      by_cases he : j ∈ S
      · dsimp only [A]
        rw [dite_eq_left he,low_fixed u hv]
      dsimp only [A,B]
      rw [dite_eq_right he,ite_eq_right hj,Matrix.mul_one,Matrix.one_mul,hi]
    rintro _ ⟨x,rfl⟩
    change SlotTensor A *ᵥ SlotTensor B *ᵥ x ∈ rareSpace V m l
    rw [Matrix.mulVec_mulVec,slot_tensor_mul,← (ortho_spec (rareSpace V m l)).2.2]
    exact ⟨SlotTensor (fun j => A j * B j) *ᵥ x,by rw [mulVecLin_apply,Matrix.mulVec_mulVec,rare_fix V _ l t ht h]⟩
  rw [Matrix.mul_assoc]
  apply fix_mul _ (ortho_spec _).2.1
  rw [(ortho_spec _).2.2,Matrix.mulVecLin_mul]
  rintro _ ⟨x,rfl⟩
  apply hh
  rw [← (ortho_spec (rareSpace V m l)).2.2]
  exact ⟨_,rfl⟩

end NoncommutingTargetRates
