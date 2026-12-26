import JointAux

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J]

theorem repeat_anchor {X : Sq D} {Y : Sq O} {A : Sq J}
    {Φ : CPTPMap (D × J) (O × J)} (a : Φ.apply (X ⊗ₖ A) = Y ⊗ₖ A) (n : ℕ) :
    (iterateAux Φ n).apply (tensorPowerMat X n ⊗ₖ A) = tensorPowerMat Y n ⊗ₖ A := by
  induction n with
  | zero =>
    rw [iterateAux, empty_tensor, empty_tensor, relabel_apply, CPTPMap.id_apply]
  | succ n ih =>
    rw [iterateAux, CPTPMap.comp_apply, rotate_tensor X, peel_tensor Y,
      relabel_apply, amp_kron, a, exchange_tensor]
    have h := relabel_apply (Equiv.refl _) (peel O J n) (amp O (iterateAux Φ n))
      (Y ⊗ₖ (tensorPowerMat X n ⊗ₖ A))
    rw [amp_kron, ih] at h
    exact h

end AnchorLift
#print axioms AnchorLift.repeat_anchor
