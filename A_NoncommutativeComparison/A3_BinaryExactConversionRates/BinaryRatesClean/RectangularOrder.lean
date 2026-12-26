import FrameMargin
import FrameSum
import PolarFrame
import OrdinaryEnds
import ScaleLaw
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem value_nonneg (h : Ordinary c g) (X : Packet L) : 0 ≤ g X := by
  rcases isEmpty_or_nonempty X.D with a | a
  · exact (ordinary_empty h X).symm.le
  exact (h.pos X a).le

theorem frame_bound (h : Ordinary c g) (X Y : Packet L) (V : Matrix Y.D X.D ℂ)
    (hv : Vᴴ*V = 1) (le : ∀ i, V * X.val i * Vᴴ ≤ Y.val i) {u : ℝ} (hu : 0 < u) :
    g X ≤ exp (u * ∑ i, c i) * g Y := by
  obtain ⟨n,W,a,b⟩ := complete_frame V hv
  obtain ⟨z,hz,e⟩ := frame_margin Y W hu
  let Z : Packet L := packetOf (fun _ => z • (1:Sq (Fin n))) (fun _ => Matrix.PosDef.one.smul hz)
  let T := formScale (fun _ => u) Y
  have cmp : g X + g Z ≤ g T := by
    refine frame_sum h X Z T V W a b (fun i => ?_)
    change V * X.val i * Vᴴ + W * (z • (1:Sq (Fin n))) * Wᴴ ≤ exp u • Y.val i
    apply (add_le_add (le i) (e i)).trans
    rw [sub_smul,one_smul,add_sub_cancel]
  have scale : g T = exp (u * ∑ i, c i) * g Y := by
    simpa only [← Finset.mul_sum] using scale_ordinary h (fun _ => u) Y
  exact ((le_add_of_nonneg_right (value_nonneg h Z)).trans cmp).trans_eq scale

theorem isometric_order (h : Ordinary c g) : IsometricOrder g := by
  intro X Y V hv le
  have a : Tendsto (fun u : ℝ => exp (u*(∑ i, c i)) * g Y) (𝓝[>] 0)
      (𝓝 (exp (0*(∑ i, c i)) * g Y)) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      continuous_const).continuousWithinAt
  rw [zero_mul,exp_zero,one_mul] at a
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact frame_bound h X Y V hv le hu

theorem expanding_order (h : Ordinary c g) (a : Expanding g) : StretchOrder g :=
  stretch_order (isometric_order h) a

end CongruentForms
#print axioms CongruentForms.value_nonneg
#print axioms CongruentForms.frame_bound
#print axioms CongruentForms.isometric_order
#print axioms CongruentForms.expanding_order
