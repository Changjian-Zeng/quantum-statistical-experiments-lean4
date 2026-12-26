import RayConverse
import ArithmeticMoment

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

structure UpperLaw (c : L → ℝ) (N : ∀ W : Packet L, Sq W.D) : Prop where
  scale : ∀ (W : Packet L) (t : L → ℝ) (h : ∀ i, 0 < t i),
    N (stretchBy t h W) = weightFactor c t • N W
  le : ∀ W, N W ≤ ∑ i, degreePart c i • W.val i

theorem ray_iff_pure (r : Ordinary c g) (s : SectionLaw c p N)
    (m : ∀ i, Compatible (M i)) (e : ∀ i, Reflects (N i) (M i))
    (u : ∀ i, p i = degreePart c → UpperLaw c (N i)) :
    RayTest c g ↔ PureTest c g (fun i : {i // p i = degreePart c} => M i.val) := by
  refine ⟨fun b => pure_of_ray r b s m e, ?_⟩
  exact ray_of_pure (N := fun i : {i // p i = degreePart c} => N i.val) r
    (fun i => s.valid i.val) (fun i => m i.val) (fun i => e i.val)
    (fun i => arithmetic_moment r.nonneg r.degree (s.valid i.val)
      (u i.val i.property).scale (u i.val i.property).le)

end CircleLimits
#print axioms CircleLimits.UpperLaw
#print axioms CircleLimits.ray_iff_pure
