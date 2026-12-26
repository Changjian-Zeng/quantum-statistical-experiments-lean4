import PhaseOrderBound
import PhaseSlope
noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments CircleLimits
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {J : Type*} {p : J → L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

theorem scalar_complete {F : ∀ W : Packet L, Sq W.D} {w : L → ℝ}
    (n : Compatible F) (hs : ∑ i, w i = 1) (a : ∀ W, F W ≤ ∑ i, w i • W.val i)
    (y : L → ℝ) : F (scalarInput y) = exp (CircleLimits.slope w y) • (1 : Sq Unit) := by
  have b := label_slope w y hs (fun t => labelValue F (fun i => t * y i))
    (fun t => label_pos n _) (fun r s => by
      simp only [add_mul]
      exact label_mul n _ _) (fun t => label_le a _)
  simp only [one_mul] at b
  rw [label_eq n y,b]

theorem label_scale (d : CircleLaw c p N M) : LabelScale p N :=
  fun i => label_tilt (d.total i) (d.left i)
    (scalar_complete (d.left i) (d.total i) (d.upper i))

end CircleRead
#print axioms CircleRead.scalar_complete
#print axioms CircleRead.label_scale
