import OrderColumnLift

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

open Real
variable {L : Type} [Fintype L] {n : ℕ}

omit [Fintype L] in
theorem plus_column (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) {R : Matrix (Fin n → I) O ℂ} {m : ℝ}
    (hm : 0 < m) (e : ∀ i, fcBlock Z n i * R = (m:ℂ) • (R * B i))
    (a : L → Fin 2) (s : L → ℝ) (l : L) :
    (show Sq (Fin n → u.F) from (plusInput (sample (blockChart u n) (fcBlock_state hz n) a s)).val l) * meetColumn u v R =
      exp (s l * log m) • (meetColumn u v R * (show Sq v.F from (plusInput (sample v hy a s)).val l)) := by
  rw [sample_plus,sample_plus]
  apply inv_weighted (chart_definite _ (fcBlock_state hz n) _ _) (chart_definite _ hy _ _)
  rw [tensor_form u hz, ← neg_mul]
  exact form_column hz hy u v hm e _ _

theorem pair_frame (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (v : Charts (WordFixed.compressed Z n)) (a : L → Fin 2) (s : L → ℝ)
    (i : PhaseLabel (Pairs L)) (hq : 0 < pairOrder s (freq i)) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample v ((word_exact Z n).2.2 hz) a s)) =
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder s (freq i))
      (plusInput (sample u hz a s)) ^ n := by
  rw [← pair_tensor_value _ _ _ _ hq, ← sample_plus_tensor]
  symm
  unfold traceValue
  apply congrArg Complex.re
  apply frame_preserve hz u v
  intro R m hm e
  let X := plusInput (sample (blockChart u n) (fcBlock_state hz n) a s)
  let Y := plusInput (sample v ((word_exact Z n).2.2 hz) a s)
  have h := pair_weighted i X Y (meetColumn u v R) (fun l => s l * log m)
    (plus_column hz ((word_exact Z n).2.2 hz) u v hm e a s)
  have p := compatible_read i
  have q := compatible_read (reflect i)
  refine mass_weighted (overlap_pos p q X) (overlap_pos p q Y) hm ?_ h
  have hp := inv_pos.mp hq
  change (∑ l, s l * log m * pairMass (freq i) l) * (∑ l, s l * pairMass (freq i) l)⁻¹ = _
  simp_rw [mul_right_comm _ (log m), ← Finset.sum_mul]
  rw [mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul]

end ArcOrder
#print axioms ArcOrder.plus_column
#print axioms ArcOrder.pair_frame
