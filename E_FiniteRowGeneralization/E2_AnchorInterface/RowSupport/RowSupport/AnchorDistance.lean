import RowSupport.AnchoredRows
import RowSupport.OrderedEvent
import TraceChannel

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {K : Fin 3 → Sq H}
    {Z : Fin 3 → Sq (Fin 3)}

/-- Every finite, common-support auxiliary has the same lower bound.
The output rows can have arbitrary off-diagonal entries. -/
theorem anchor_distance_bound (hz : ∀ i, IsQuantumState (Z i))
    (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (h : Exact (fun i => anchorInput i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    (he : Z 0 = anchorGoal 0) :
    ∃ i, 1/50 ≤ traceDist (Z i) (anchorGoal i) (hz i).1.1 (anchor_goal_state i).1.1 := by
  obtain ⟨e₀,e₁,e₂⟩ := anchor_events
  rw [← he] at e₀
  have sub (i j) : supportedIn (K i) (K j) :=
    domain_of_range (hk i).1 (hk j).1 (hs i j).le
  have a := row_event_order anchor_input_state hz hk h (sub 1 2) (sub 1 0) e₀
    (c := 1) (d := 1) zero_le_one zero_le_one (by simpa only [one_smul] using anchor_left_order)
  have b := row_event_order anchor_input_state hz hk h (sub 2 1) (sub 2 0) e₀
    (c := 1) (d := 1) zero_le_one zero_le_one (by simpa only [one_smul] using anchor_right_order)
  rw [one_mul] at a b
  have e := le_antisymm a b
  by_contra! hlt
  have p := abs_lt.mp ((row_event_distance (hz 1) (anchor_goal_state 1) 1).trans_lt (hlt 1))
  have q := abs_lt.mp ((row_event_distance (hz 2) (anchor_goal_state 2) 1).trans_lt (hlt 2))
  rw [e₁, e] at p
  rw [e₂] at q
  linarith only [p.1, q.2]

end QuantumCommon
