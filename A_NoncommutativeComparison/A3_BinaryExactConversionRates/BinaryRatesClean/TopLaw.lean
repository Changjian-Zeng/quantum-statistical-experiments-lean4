import PeakConclusion
import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms

structure TopLaw (R : Packet L → ℝ) : Prop where
  pos : ∀ X : Packet L, Nonempty X.D → 0 < R X
  one : R (Packet.one L) = 1
  add : ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → R (X.sum Y) = max (R X) (R Y)
  mul : ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → R (X.prod Y) = R X * R Y
  scale : ∀ (X : Packet L), Nonempty X.D → ∀ (a : ℝ) (h : 0 < a),
    R (stretchBy (fun _ => a) (fun _ => h) X) = a * R X

end ExteriorPowers
#print axioms ExteriorPowers.TopLaw
