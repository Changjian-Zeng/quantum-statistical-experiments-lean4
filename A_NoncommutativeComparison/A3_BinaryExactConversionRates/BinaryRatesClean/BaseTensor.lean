import AnchorColumns
import BaseValid
import ChartTensor

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid RegularBridge WindowBridge ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem base_definite (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) :
    (baseState u).PosDef := by
  rw [← form_base hz]
  exact chart_definite u hz 0 (-1)

theorem base_tensor (u : Charts Z) (n : ℕ) :
    baseState (blockChart u n) = tensorPowerMat (baseState u) n := by
  change (rect u.H n)ᴴ * rect (Z 0) n * rect u.H n = rect (u.Hᴴ * Z 0 * u.H) n
  rw [rect_star,rect_mul,rect_mul]

theorem weak_tensor (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (s : ℝ) (n : ℕ) :
    CFC.sqrt ((blockChart u n).form 1 s) = tensorPowerMat (CFC.sqrt (u.form 1 s)) n := by
  rw [(blockChart u n).form_restore (fcBlock_state hz n)]
  exact u.root_tensor hz n 1 s

end AnchorLift
#print axioms AnchorLift.base_definite
#print axioms AnchorLift.base_tensor
#print axioms AnchorLift.weak_tensor
