import QuantumCommon.Core
import Diag

/-! A symmetric quadratic form at a positive definite reference matrix. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def meanPair (R X Y : Sq I) : ℝ :=
  (mpow R (-1/2) * X * mpow R (-1/2) * Y).trace.re

def meanAdjoint (T : CPTPMap I J) (R : Sq I) (S : Sq J) (U : CPTPMap J I) : Prop :=
  T.apply R = S ∧ U.apply S = R ∧
    ∀ X Y, meanPair S (T.apply X) Y = meanPair R X (U.apply Y)

end QuantumCommon
