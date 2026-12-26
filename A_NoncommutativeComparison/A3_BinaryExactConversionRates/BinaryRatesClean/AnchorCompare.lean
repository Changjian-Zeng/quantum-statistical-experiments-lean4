import ArcOptimum
import AnchorFrame
import PetzColumn
import PacketCompare
import AnchorBlock

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

variable {L : Type} [Fintype L]

include hz in
theorem anchor_nonempty (u : Charts Z) (p : HasAnchor Z) : Nonempty u.F := by
  by_contra! h
  have a := (hz 0).2
  rw [← anchor_restore hz u p] at a
  simp [Matrix.trace, Matrix.mul_apply] at a

theorem anchor_compare (u : Charts Z) (v : Charts B) {K : J → Matrix O I ℂ}
    (hk : ∑ k, (K k)ᴴ * K k = 1) (hb : ∀ i, ∑ k, K k * Z i * (K k)ᴴ = B i)
    (p : HasAnchor Z) (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (i : PhaseLabel (Pairs (Option L))) {q : ℝ} (hq : 0 < q) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) q (anchorInput v hy s) ≤
      (Fintype.card v.F : ℝ) * ((Fintype.card J : ℝ)^2) ^ q *
        traceValue (TargetForms.overlap (readOp i) (partner i)) q (anchorInput u hz s) := by
  have a := chart_definite u hz 0 (-1)
  have b := chart_definite v hy 0 (-1)
  let H := meetKraus u v K
  have h := reverse_gram a b H (anchor_kraus u v hz hy hk hb p)
  refine packet_compare i (anchorInput v hy s) (anchorInput u hz s)
    (reverseKraus _ _ H) h ?_ hq
  intro j k
  cases j with
  | none => exact reverse_base a b H (meet_kraus u v hz hy hk hb).2 k
  | some l => exact reverse_row a b H k (meet_power u v hz hy hk hb 1 k (d l) (f l))

end ArcOrder
#print axioms ArcOrder.anchor_nonempty
#print axioms ArcOrder.anchor_compare
