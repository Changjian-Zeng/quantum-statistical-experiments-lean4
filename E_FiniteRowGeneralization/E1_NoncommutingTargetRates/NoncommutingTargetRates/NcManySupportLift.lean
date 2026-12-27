import NcManySupportPair

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m : ℕ} {U Q D I O : Type}
variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

theorem many_atom_both (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (a : Atom m U I O) :
    let H := FloorSupport m U Q (I × O)
    let A := ManyChoi (ExtendSlots (LiftSlot Q h) (AtomMat a))
    H * A = A ∧ A * H = A := by
  have hp (i : Fin m) := lift_choi_support Q h (GridMap (LetterMat (a.1 i)))
  have hl (i : Fin m) : FloorK U Q * SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) =
      SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) := (hp i).1
  have hr (i : Fin m) : SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) * FloorK U Q =
      SlotChoi (LiftSlot Q h (LetterMat (a.1 i))) := (hp i).2
  have he : FloorSupport m U Q (I × O) =
      FloorTensor (fun _ : Fin m => FloorK U Q) (1 : Sq (I × O)) :=
    (floor_tensor_const _ _ _).symm
  rw [he,extend_tensor,many_shuffle_tensor]
  constructor
  · rw [floor_tensor_mul,Matrix.one_mul,funext hl]
  · rw [floor_tensor_mul,Matrix.mul_one,funext hr]

theorem many_extend_both (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (T : Super m U I O) :
    let H := FloorSupport m U Q (I × O)
    let A := ManyChoi (ExtendSlots (LiftSlot Q h) T)
    H * A = A ∧ A * H = A := by
  let L := (ManyChoiMap m (U ⊕ Q) I O).comp (ExtendMap m I O (LiftSlot Q h))
  let H := FloorSupport m U Q (I × O)
  have ha (p : Atom m U I O) : H * L (AtomMat p) = L (AtomMat p) ∧
      L (AtomMat p) * H = L (AtomMat p) := many_atom_both Q h p
  change H * L T = L T ∧ L T * H = L T
  rw [← basis_atom_sum T,map_sum]
  constructor
  · rw [Matrix.mul_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul,Matrix.mul_smul,(ha _).1]
  · rw [Matrix.sum_mul]
    exact sum_congr rfl fun x _ => by rw [map_smul,Matrix.smul_mul,(ha _).2]

theorem many_action_both (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (T : Super m U I O) :
    let H := ManySupport m U Q I O
    let A := choiOnPairs (ActionMap (ExtendSlots (LiftSlot Q h) T))
    H * A = A ∧ A * H = A := by
  let X := ExtendSlots (LiftSlot Q h) T
  refine many_fixed_pair (manyPair m (U ⊕ Q) I O) _ _ _ _ many_support_pair ?_
    (many_extend_both Q h T)
  exact (many_shuffle (ActionMap X)).symm.trans
    (congrArg (fun W : Super m (U ⊕ Q) I O => ManyChoi W) (action_grid X))

theorem many_lift_support (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O)) :
    let H := ManySupport m U Q I O
    let A := choiOnPairs (ActionMap (ExtendSlots (LiftSlot Q h) (SuperMat m U I O T)))
    H * A = A ∧ A * H = A :=
  many_action_both Q h (SuperMat m U I O T)

end NoncommutingTargetRates
