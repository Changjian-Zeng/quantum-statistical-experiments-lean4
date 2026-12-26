import WideRatios
import AnchorFinite

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CircleRead
open JointGrid CongruentForms ArcForms
set_option maxHeartbeats 1200000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def unitValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  {x | ∃ j k : PhaseLabel (Option (Fin 2)), 0 < tableOrder (fun _ => 1) j k ∧
    traceRatio x (directPair j k) (tableOrder (fun _ => 1) j k)
      (plusInput (sample u hz id (fun _ => 1))) (plusInput (sample v hy id (fun _ => 1)))}

def equalValues (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z))
    (v' : Charts (swapPair B)) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  squareValues Z B ∪ unitValues u v hz hy ∪
    (upperValues u v hz hy ∪ upperValues u' v' (swap_state hz) (swap_state hy))

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z)) (v' : Charts (swapPair B))

theorem unit_subset [Nonempty u.F] :
    unitValues u v hz hy ⊆ lowerValues u v hz hy := by
  rintro x ⟨j, k, q, z⟩
  exact ⟨inferInstance, Fin 2, inferInstance, inferInstance, id, fun _ => 1,
    Or.inl ⟨fun _ => one_pos, fun _ => le_rfl, j, k, q, z⟩⟩

theorem equal_closed
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    {R : ℝ} (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (equalValues u v u' v' hz hy) := by
  have : Nonempty u.F := anchor_nonempty hz u h.le
  have : Nonempty v.F := anchor_nonempty hy v t.le
  rw [equalValues, lowerBounds_union, lowerBounds_union]
  refine ⟨⟨?_, ?_⟩, twin_bound hz hy u v u' v' h t g⟩
  · exact square_lower (square_limit hz hy (anchor_overlap hz h.le) (anchor_overlap hy t.le) g)
  · exact fun _ e => lower_closed hz hy u v g (unit_subset hz hy u v e)

theorem equal_nonempty
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    (ne : B 0 ≠ B 1) : (equalValues u v u' v' hz hy).Nonempty := by
  obtain ⟨x, e⟩ := square_nonempty Z hy (anchor_overlap hy t.le) ne
  exact ⟨x, Or.inl (Or.inl e)⟩

end ArcOrder
#print axioms ArcOrder.unitValues
#print axioms ArcOrder.equalValues
#print axioms ArcOrder.unit_subset
#print axioms ArcOrder.equal_closed
#print axioms ArcOrder.equal_nonempty
