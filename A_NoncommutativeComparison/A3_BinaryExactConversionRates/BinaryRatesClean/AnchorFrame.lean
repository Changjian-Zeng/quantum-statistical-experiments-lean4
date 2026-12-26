import AnchorPacket

noncomputable section
namespace ArcOrder
open Matrix JointGrid CongruentForms QuantumCommon WordFixed QCert CircleRead SlopeForms
open BlockDiagMemory RegularBridge WindowBridge TargetForms PeakForms Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2300000

variable {L I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O} {n : ℕ}

theorem anchor_tensor (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (s : L → ℝ) (n : ℕ) :
    anchorInput (blockChart u n) (fcBlock_state hz n) s = (anchorInput u hz s).tensor n := by
  unfold anchorInput Packet.tensor
  congr 1
  funext l
  cases l with
  | none => exact tensor_form u hz 0 (-1) n
  | some l =>
    change CFC.sqrt ((blockChart u n).form 0 (-1)) * (blockChart u n).form 1 (s l) *
        CFC.sqrt ((blockChart u n).form 0 (-1)) =
      tensorPowerMat (CFC.sqrt (u.form 0 (-1)) * u.form 1 (s l) * CFC.sqrt (u.form 0 (-1))) n
    rw [tensor_form u hz, tensor_form u hz]
    change CFC.sqrt (tensorPowerMat (u.form 0 (-1)) n) * tensorPowerMat (u.form 1 (s l)) n *
      CFC.sqrt (tensorPowerMat (u.form 0 (-1)) n) = _
    rw [section_sqrt_tensor (chart_definite u hz 0 (-1)), tensorPowerMat_mul, tensorPowerMat_mul]

theorem anchor_column (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) {R : Matrix (Fin n → I) O ℂ} {m : ℝ}
    (hm : 0 < m) (e : ∀ i, fcBlock Z n i * R = (m:ℂ) • (R * B i))
    (s : L → ℝ) (l : Option L) :
    (show Sq (Fin n → u.F) from (anchorInput (blockChart u n) (fcBlock_state hz n) s).val l) *
      meetColumn u v R =
      exp (anchorWeight s l * log m) • (meetColumn u v R *
        (show Sq v.F from (anchorInput v hy s).val l)) := by
  have f (i : Fin 2) (r : ℝ) :
      (show Sq (Fin n → u.F) from (blockChart u n).form i r) * meetColumn u v R =
        exp (-r * log m) • (meetColumn u v R * v.form i r) := by
    rw [tensor_form u hz]
    exact form_column hz hy u v hm e i r
  cases l with
  | none =>
    have p := f 0 (-1)
    rw [neg_neg] at p
    exact p
  | some l =>
    have p := weighted_sandwich (R := meetColumn u v R)
      (chart_definite (blockChart u n) (fcBlock_state hz n) 0 (-1))
      (chart_definite v hy 0 (-1)) (f 0 (-1)) (f 1 (s l))
    rw [show -(-1 : ℝ) * log m + -s l * log m = (1-s l) * log m by ring] at p
    exact p

theorem anchor_frame [Fintype L] (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (v : Charts (WordFixed.compressed Z n)) (s : L → ℝ)
    (i : PhaseLabel (Pairs (Option L))) (hq : 0 < pairOrder (anchorWeight s) (freq i)) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder (anchorWeight s) (freq i))
      (anchorInput v ((word_exact Z n).2.2 hz) s) =
    traceValue (TargetForms.overlap (readOp i) (partner i)) (pairOrder (anchorWeight s) (freq i))
      (anchorInput u hz s) ^ n := by
  rw [← pair_tensor_value _ _ _ _ hq, ← anchor_tensor]
  symm
  unfold traceValue
  apply congrArg Complex.re
  apply frame_preserve hz u v
  intro R m hm e
  let X := anchorInput (blockChart u n) (fcBlock_state hz n) s
  let Y := anchorInput v ((word_exact Z n).2.2 hz) s
  have h := pair_weighted i X Y (meetColumn u v R) (fun l => anchorWeight s l * log m)
    (anchor_column hz ((word_exact Z n).2.2 hz) u v hm e s)
  have p := compatible_read i
  have q := compatible_read (reflect i)
  refine mass_weighted (overlap_pos p q X) (overlap_pos p q Y) hm ?_ h
  have hp := inv_pos.mp hq
  change (∑ l, anchorWeight s l * log m * pairMass (freq i) l) *
    (∑ l, anchorWeight s l * pairMass (freq i) l)⁻¹ = _
  simp_rw [mul_right_comm _ (log m), ← Finset.sum_mul]
  rw [mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul]

end ArcOrder
#print axioms ArcOrder.anchor_tensor
#print axioms ArcOrder.anchor_column
#print axioms ArcOrder.anchor_frame
