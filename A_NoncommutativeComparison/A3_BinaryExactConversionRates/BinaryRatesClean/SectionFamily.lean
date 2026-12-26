import SectionCompare
import SectionLoss
import SectionPower
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open CircleLimits SphereMoments

structure JointIndex (c : L → ℝ) where
  θ : ℝ
  ht : 0 < θ
  hu : θ ≤ 1
  w : Pairs L → ℝ
  law : Matching (enlarged θ c) w

structure JointData (j : JointIndex c) where
  I : Type
  p : I → Pairs L → ℝ
  N : I → ∀ W : Packet (Pairs L), Sq W.D
  M : I → ∀ W : Packet (Pairs L), Sq W.D
  law : CircleLaw j.w p N M
  bound : StaticChecks p N

variable {j : JointIndex c}

def outputMap (a : JointData j) (i : a.I) :=
  raisedRead (2*j.θ) (overlap (a.N i) (a.M i))

abbrev jointDomain (A : ∀ j : JointIndex c, JointData j) :=
  Σ j : JointIndex c, {i : (A j).I // (A j).p i = j.w}

def outputs (A : ∀ j : JointIndex c, JointData j) (i : jointDomain A) :=
  outputMap (A i.1) i.2.val

theorem output_top (a : JointData j) (i : a.I) (X : Packet L) [Nonempty X.D] :
    topValue (outputMap a i) (2*j.θ) X = topValue (overlap (a.N i) (a.M i)) 1 X :=
  raised_peak (mul_pos two_pos j.ht) X (overlap_pos (a.law.left i) (a.law.right i) X)

theorem outputs_bound (A : ∀ j : JointIndex c, JointData j)
    (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {θ : ℝ} {s : ℂ} (ht : 0 < θ) (hu : θ ≤ 1) (b : JointWitness c X Y θ s) :
    ∃ i : jointDomain A, ‖s‖^2 * topValue (outputs A i) (2*θ) Y ≤
      (2 * (Fintype.card Y.D : ℝ)) * topValue (outputs A i) (2*θ) X := by
  obtain ⟨u,v,rfl,w,m,r⟩ := b
  let j : JointIndex c := ⟨θ,ht,hu,w,m⟩
  let d := A j
  obtain ⟨i,e,h⟩ := section_compare m.1 m.2.1 d.law d.bound X Y u v r
  refine ⟨⟨j,⟨i,e⟩⟩,?_⟩
  change _ * topValue (outputMap d i) (2*j.θ) Y ≤ _ * topValue (outputMap d i) (2*j.θ) X
  rwa [output_top,output_top]

theorem outputs_reading (h : Ordinary c g) (A : ∀ j : JointIndex c, JointData j)
    (m : ∀ i, Compatible (outputs A i)) : VectorReading c (outputs A) := by
  intro X Y hx hy z θ ht hu s l b t a
  refine section_loss m X Y ht l (fun k hk => ?_) t a
  have : Nonempty (symPacket X k).D := sym_inhabited X k
  have : Nonempty (symPacket Y k).D := sym_inhabited Y k
  exact outputs_bound A _ _ ht hu (joint_power h ht hu b k hk)
end TargetForms
#print axioms TargetForms.JointIndex
#print axioms TargetForms.JointData
#print axioms TargetForms.outputMap
#print axioms TargetForms.jointDomain
#print axioms TargetForms.outputs
#print axioms TargetForms.output_top
#print axioms TargetForms.outputs_bound
#print axioms TargetForms.outputs_reading
