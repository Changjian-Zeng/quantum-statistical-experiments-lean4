import ClosedPair
import AnchorSlope

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CongruentForms CircleRead PeakForms TargetForms
open WordFixed QuantumCommon BlockDiagMemory SlopeForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {L : Type} [Fintype L]

def tableOrder (s : L → ℝ) (j k : PhaseLabel (Option L)) : ℝ :=
  (∑ l, s l * marginal j k l)⁻¹

theorem table_order_join (s : L → ℝ) (j k : PhaseLabel (Option L)) :
    pairOrder s (freq (joinLabel j k)) = tableOrder s j k := by
  simp only [pairOrder, marginal_sum]
  rfl

theorem table_trace (s : L → ℝ) (j k : PhaseLabel (Option L)) (X : Packet L) :
    traceValue (directPair j k) (tableOrder s j k) X =
      traceValue (TargetForms.overlap (readOp (joinLabel j k)) (partner (joinLabel j k)))
        (pairOrder s (freq (joinLabel j k))) X := by
  rw [table_order_join]
  exact direct_trace (joinLabel j k) X _

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O} {R : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B)

theorem pair_actual [Nonempty u.F] [Nonempty v.F] (g : R ∈ blockSlopes (plainBlocks Z B))
    (a : L → Fin 2) (s : L → ℝ) (j k : PhaseLabel (Option L))
    (p : ∀ l, 0 < s l) (h : ∀ l, s l ≤ 1) (q : 0 < tableOrder s j k) :
    AtSlope R (directPair j k) (tableOrder s j k)
      (plusInput (sample u hz a s)) (plusInput (sample v hy a s)) := by
  rw [← table_order_join] at q
  exact (direct_slope (joinLabel j k) s R _ _).mpr
    (full_pair_slope hz hy u v g a s (joinLabel j k) p h q)

theorem anchor_actual (p : HasAnchor Z) (t : HasAnchor B) (g : R ∈ blockSlopes (plainBlocks Z B))
    (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (j k : PhaseLabel (Option (Option L))) (q : 0 < tableOrder (anchorWeight s) j k) :
    R * Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput v hy s)) ≤
    Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput u hz s)) := by
  rw [← table_order_join] at q
  rw [table_trace, table_trace]
  exact anchor_slope hz hy u v p t g s d f (joinLabel j k) q

end ArcOrder
#print axioms ArcOrder.tableOrder
#print axioms ArcOrder.table_order_join
#print axioms ArcOrder.table_trace
#print axioms ArcOrder.pair_actual
#print axioms ArcOrder.anchor_actual
