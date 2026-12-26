import EquivalentTests

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def LevelTest (v : L → ℝ) (g : Packet L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → g X = 2 → g Y = 1 →
    ∃ i, traceValue (M i) (∑ j,v j) Y ≤ traceValue (M i) (∑ j,v j) X

end ExteriorPowers
#print axioms ExteriorPowers.LevelTest
