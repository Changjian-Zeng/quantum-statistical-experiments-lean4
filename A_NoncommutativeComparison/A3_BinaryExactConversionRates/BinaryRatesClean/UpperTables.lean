import TableSlope

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CircleRead PeakForms WordFixed QuantumCommon BlockDiagMemory

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def upperValues (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  {x | ∃ (L : Type) (_ : Fintype L) (s : L → ℝ) (j k : PhaseLabel (Option (Option L))),
    (∀ l, 0 < s l) ∧ (∀ l, s l < 1) ∧ 0 < tableOrder (anchorWeight s) j k ∧
    0 < Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput v hy s)) ∧
    x = Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput u hz s)) /
      Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
        (anchorInput v hy s))}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) (h : HasAnchor Z) (t : HasAnchor B) {R : ℝ}

include h t

theorem anchor_closed {L : Type} [Fintype L]
    (g : R ∈ closure (blockSlopes (plainBlocks Z B)))
    (s : L → ℝ) (d : ∀ l, 0 < s l) (f : ∀ l, s l < 1)
    (j k : PhaseLabel (Option (Option L))) (q : 0 < tableOrder (anchorWeight s) j k) :
    R * Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput v hy s)) ≤
    Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
      (anchorInput u hz s)) := by
  let x := Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
    (anchorInput u hz s))
  let y := Real.log (traceValue (directPair j k) (tableOrder (anchorWeight s) j k)
    (anchorInput v hy s))
  have c : IsClosed {r : ℝ | r * y ≤ x} :=
    isClosed_le (continuous_id.mul continuous_const) continuous_const
  exact closure_minimal (fun _ a => anchor_actual hz hy u v h t a s d f j k q) c g

theorem upper_bound (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (upperValues u v hz hy) := by
  rintro _ ⟨L,fl,s,j,k,d,f,q,py,rfl⟩
  exact (le_div_iff₀ py).mpr (anchor_closed hz hy u v h t g s d f j k q)

end ArcOrder
#print axioms ArcOrder.upperValues
#print axioms ArcOrder.anchor_closed
#print axioms ArcOrder.upper_bound
