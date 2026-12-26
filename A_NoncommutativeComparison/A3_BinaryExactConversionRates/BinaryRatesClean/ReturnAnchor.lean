import RepeatAnchor
import MixedPrep

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge JointGrid
open scoped Kronecker

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J]

def withAnchor (Φ : CPTPMap (D × J) (O × J)) {A : Sq J}
    (ha : IsQuantumState A) (n : ℕ) : CPTPMap (Fin n → D) (Fin n → O) :=
  (partialChannel (Fin n → O) J).comp ((iterateAux Φ n).comp (mixedPrep (Fin n → D) ha))

theorem return_anchor {X : Sq D} {Y : Sq O} {A : Sq J}
    {Φ : CPTPMap (D × J) (O × J)} (ha : IsQuantumState A)
    (a : Φ.apply (X ⊗ₖ A) = Y ⊗ₖ A) (n : ℕ) :
    (withAnchor Φ ha n).apply (tensorPowerMat X n) = tensorPowerMat Y n := by
  rw [withAnchor, CPTPMap.comp_apply, CPTPMap.comp_apply, mixed_apply, repeat_anchor a]
  change (binChannel_drop (Fin n → O) J).apply (tensorPowerMat Y n ⊗ₖ A) = _
  rw [binChannel_drop_tensor, ha.2, one_smul]

end AnchorLift
#print axioms AnchorLift.withAnchor
#print axioms AnchorLift.return_anchor
