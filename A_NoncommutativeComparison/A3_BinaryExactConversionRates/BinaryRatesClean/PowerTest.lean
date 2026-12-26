import JointWeights
import PowerColumn
import PowerSandwich
import PowerVector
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

open CircleLimits

omit [Fintype L] in
theorem augmented_power (X Y : Packet L) (k : ℕ) :
    (fun i => (jointColumn X.D Y.D k)ᴴ * tensorPowerMat (augmented X Y i) k *
      jointColumn X.D Y.D k) = augmented (symPacket X k) (symPacket Y k) := by
  funext i
  cases i with
  | none => rw [augmented,tensorPowerMat_one,Matrix.mul_one,joint_iso]; rfl
  | some i => rw [augmented,joint_column,sym_reciprocal (Y.hp i)]; rfl

theorem marker_power (u v : D → ℂ) (E : Type) [Fintype E] [DecidableEq E] (k : ℕ) :
    (jointColumn D E k)ᴴ * tensorPowerMat (marker u v E) k * jointColumn D E k =
    marker (pureCoord k u) (pureCoord k v) ↥(typeSet E k) := by
  have t : vecMulVec (star u) v = (vecMulVec v (star u))ᵀ := by
    ext i j : 1
    exact mul_comm _ _
  rw [marker,t,joint_column,TargetForms.sym_outer,symAct_one,marker]
  congr 1
  ext i j : 1
  exact mul_comm _ _

theorem joint_power (h : Ordinary c g) [Nonempty Y.D] {θ : ℝ} {s : ℂ}
    (ht : 0 < θ) (hu : θ ≤ 1) (b : VectorWitness c X Y θ s) (k : ℕ) (hk : 0 < k) :
    JointWitness c (symPacket X k) (symPacket Y k) θ (s^k) := by
  obtain ⟨u,v,e,t⟩ := target_test b
  have q := target_compress t hk (jointColumn X.D Y.D k)
  rw [augmented_power,marker_power] at q
  obtain ⟨nn,hs⟩ := enlarged_law h ht hu
  let U := symPacket X k
  let V := symPacket Y k
  let a : U.D → ℂ := pureCoord k u
  let d : U.D → ℂ := pureCoord k v
  have : Nonempty V.D := sym_inhabited Y k
  have r (n : ℕ) : ((tensorPowerMat (marker a d V.D) n).rank : ℝ) ≤
      (Fintype.card V.D : ℝ)^n := by exact_mod_cast full_rank a d V.D n
  have test := paired_test nn hs (augmented_pos U V) q
    (show (0:ℝ) < Fintype.card V.D by exact_mod_cast Fintype.card_pos (α:=V.D)) r
  exact ⟨a,d,(pure_pair_power u v k).trans (congrArg (· ^ k) e),
    matching_degrees nn hs (doubled_pos (augmented_pos U V)) test⟩

theorem joint_powers (h : Ordinary c g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {z : ℝ} (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧
      ∀ k : ℕ, 0 < k → JointWitness c (symPacket X k) (symPacket Y k) θ (s^k) := by
  obtain ⟨θ,ht,hu,s,l,b⟩ := common_vector h X Y hz
  exact ⟨θ,ht,hu,s,l,joint_power h ht hu b⟩
end TargetForms
#print axioms TargetForms.augmented_power
#print axioms TargetForms.marker_power
#print axioms TargetForms.joint_power
#print axioms TargetForms.joint_powers
