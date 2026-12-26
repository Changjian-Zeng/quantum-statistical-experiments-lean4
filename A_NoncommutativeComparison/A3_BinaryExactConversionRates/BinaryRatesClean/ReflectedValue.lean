import ReverseLaw
import InverseOrder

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

def rayPoint (X Y : Packet L) (x : X.D → ℂ) : (reverseInput X Y).D → ℂ :=
  paired (star x) (omega Y.D)

def rayValue (N : I → ∀ W : Packet L, Sq W.D) (X Y : Packet L) (x : X.D → ℂ)
    (i : I) : ℝ := inverseForm (N i (reverseInput X Y)) (rayPoint X Y x)

theorem ray_unit [Nonempty Y.D] {x : X.D → ℂ} (u : star x ⬝ᵥ x = 1) :
    star (rayPoint X Y x) ⬝ᵥ rayPoint X Y x = 1 :=
  pure_unit (β := Y.D) x u

theorem ray_positive [Nonempty Y.D] {x : X.D → ℂ} (u : star x ⬝ᵥ x = 1)
    (n : ∀ i, Compatible (N i)) (i : I) : 0 < rayValue N X Y x i :=
  inverse_pos ((n i).pos _) (ray_unit u)

theorem ray_identity {i : I} (m : Compatible (M i)) (e : Reflects (N i) (M i))
    (X Y : Packet L) (x : X.D → ℂ) :
    rayValue N X Y x i = pureValue (M i X) (M i Y) x := by
  unfold rayValue inverseForm
  rw [e X Y]
  exact congrArg (fun A : Sq (X.D × Y.D × Y.D) =>
    (star (rayPoint X Y x) ⬝ᵥ (A *ᵥ rayPoint X Y x)).re) (reverse_product (m.pos X) (m.pos Y))

end CircleLimits
#print axioms CircleLimits.rayPoint
#print axioms CircleLimits.rayValue
#print axioms CircleLimits.ray_unit
#print axioms CircleLimits.ray_positive
#print axioms CircleLimits.ray_identity
