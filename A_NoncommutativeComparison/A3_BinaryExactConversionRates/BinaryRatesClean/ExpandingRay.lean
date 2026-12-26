import CircleConclusion
import RayDirection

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

theorem pair_kernel_eq (X Y : Packet L) :
    RayForms.pairKernel X (RayForms.amplified Y) = (reverseInput X Y).val := by
  funext i
  change (X.val i).map star ⊗ₖ ((Y.val i) ⊗ₖ (1 : Sq Y.D))⁻¹ =
    (X.val i).map star ⊗ₖ ((Y.val i)⁻¹ ⊗ₖ (1 : Sq Y.D))
  have a : ((Y.val i) ⊗ₖ (1 : Sq Y.D))⁻¹ = (Y.val i)⁻¹ ⊗ₖ (1 : Sq Y.D) := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (Y.hp i).isUnit), one_kronecker_one]
  rw [a]

variable [Fintype L]

theorem ray_of_expanding (r : Ordinary c g) (e : Expanding g) : RayTest c g := by
  intro X Y hx hy
  obtain ⟨x,u,p⟩ := RayForms.pure_direction r e X
  have b := p Y hy
  have eq : RayForms.pairKernel X (RayForms.amplified Y) =
      fun i => ((X.val i).map star) ⊗ₖ ((Y.val i)⁻¹ ⊗ₖ (1 : Sq Y.D)) := pair_kernel_eq X Y
  rw [eq] at b
  exact ⟨x,u,b⟩

theorem finite_of_expanding (r : Ordinary c g) (e : Expanding g) (d : CircleLaw c p N M)
    (s : SphereInput p N) :
    FiniteTest c g (fun i : {i // p i = degreePart c} => M i.val) :=
  (ray_iff_finite r d s).mp (ray_of_expanding r e)

end CircleLimits
#print axioms CircleLimits.pair_kernel_eq
#print axioms CircleLimits.ray_of_expanding
#print axioms CircleLimits.finite_of_expanding
