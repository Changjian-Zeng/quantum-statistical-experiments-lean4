import RayConclusion
import SplitConclusion

noncomputable section
namespace LayerForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers CircleLimits
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {I : Type*} {p : I → L → ℝ} {N M : I → ∀ W : Packet L, Sq W.D}
    {X Y : Packet L}

theorem sphere_resolves (h : Ordinary c g) (d : CircleLaw c p N M) (s : SphereInput p N) :
    RayForms.Resolves c (fun i : {i // p i = degreePart c} => M i.val) := by
  intro X Y hx hy x u t ht v
  have eq : RayForms.pairKernel X (RayForms.amplified Y) =
      fun i => ((X.val i).map star) ⊗ₖ ((Y.val i)⁻¹ ⊗ₖ (1 : Sq Y.D)) := pair_kernel_eq X Y
  rw [eq] at v
  have a : AllDegrees c (reverseInput X Y).val (rayPoint X Y x) t := v
  have k := section_of_sphere (d.data h.degree) s
  have unit := ray_unit (Y := Y) u
  have z := fiber_limit h.nonneg h.degree (reverseInput X Y).hp ht a
    (ray_positive u k.valid) k.has (k.mix _ _ unit) (k.adjust _ _ unit) (k.peak _ _ unit)
  have values : (fun i : {i // p i = degreePart c} => rayValue N X Y x i.val) =
      (fun i : {i // p i = degreePart c} => pureValue (M i.val X) (M i.val Y) x) :=
    funext fun i => ray_identity (d.right i.val)
      (reflects_of_product (d.left i.val) (d.cj i.val) (d.iv i.val)) X Y x
  rw [values] at z
  exact z

def SphereTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, RayForms.Concentrated c i →
    traceValue (RayForms.slot i) (∑ j, c j) X ^ a ≤
      traceValue (RayForms.slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, RayForms.Concentrated c i) → DirectionChecks c X Y a b)

theorem sphere_cases {a b : ℕ} (h : Ordinary c g) (e : Expanding g)
    (p : SphereTests c X Y a b) : RayForms.BranchCases c g X Y a b := by
  refine ⟨p.1,fun nc => ?_⟩
  obtain ⟨J,w,A,B,d,s,q⟩ := p.2 nc
  exact ⟨{i // w i = degreePart c},fun i => B i.val,fun i => d.right i.val,
    Or.inr ⟨e,sphere_resolves h d s⟩,fun i => q i.val i.property⟩

end LayerForms
#print axioms LayerForms.sphere_resolves
#print axioms LayerForms.SphereTests
#print axioms LayerForms.sphere_cases