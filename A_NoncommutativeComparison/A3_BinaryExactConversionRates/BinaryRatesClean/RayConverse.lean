import ConverseMoment
import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable {X Y : Packet L} {c : L → ℝ} {g : Packet L → ℝ}
variable {N M : I → ∀ W : Packet L, Sq W.D}

variable [Fintype L]

theorem ray_of_pure (r : Ordinary c g) (n : ∀ i, Compatible (N i))
    (m : ∀ i, Compatible (M i)) (e : ∀ i, Reflects (N i) (M i))
    (v : ∀ i (W : Packet L) k j, component (N i W) k j ≤
      weightFactor c (fun l => component (W.val l) k j))
    (b : PureTest c g M) : RayTest c g := by
  intro X Y hx hy
  obtain ⟨x,z,u,l,y⟩ := b X Y hx hy
  have eq : (fun i => rayValue N X Y x i) =
      (fun i => pureValue (M i X) (M i Y) x) :=
    funext fun i => ray_identity (m i) (e i) X Y x
  rw [← eq] at l
  have a := div_pos ((ordinary_top r).pos X hx) ((ordinary_top r).pos Y hy)
  exact ⟨x,u,converse_moment (A := fun i => N i (reverseInput X Y))
    (fun i => (n i).pos _) (reverseInput X Y).hp a (ray_unit u) l y
      (fun i => v i (reverseInput X Y))⟩

end CircleLimits
#print axioms CircleLimits.ray_of_pure
