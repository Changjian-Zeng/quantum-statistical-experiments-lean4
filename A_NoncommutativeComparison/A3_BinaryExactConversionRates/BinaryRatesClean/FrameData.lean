import LayerConclusion

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms RayForms Real
open scoped MatrixOrder ComplexOrder

def GoodFrame {L : Type} [Fintype L] (c : L → ℝ) (g : Packet L → ℝ)
    (X : Packet L) (n : ℕ) (b : ℝ) : Prop :=
  ∀ x : X.D → ℂ, (∑ i, ‖x i‖^2) = 1 →
    ∃ f : Branch (symPacket X n),
      let P : Sq (symPacket X n).D := RayForms.effect (pureCoord n x)
      (-(3 * exp (-(2*b*n)))) • (1 : Sq (symPacket X n).D) ≤ f.gram - P ∧
      f.gram - P ≤ (3 * exp (-(2*b*n))) • (1 : Sq (symPacket X n).D) ∧
      f.val c g ≤ exp (-(2*b*n)) * symRadius c g (symPacket X n)

end NearForms
#print axioms NearForms.GoodFrame
