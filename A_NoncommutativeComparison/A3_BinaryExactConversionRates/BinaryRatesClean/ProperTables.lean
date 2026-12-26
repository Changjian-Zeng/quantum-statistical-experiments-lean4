import WideRatios
import AnchorFinite
import UpperTables

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CircleRead

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def fixedValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  {x | Nonempty u.F ∧ ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L)
    (a : L → Fin 2) (s : L → ℝ), (∀ l, a l = 0 → s l = 1) ∧
    (∀ l, a l = 1 → s l < 1) ∧ lowerRatio x s (sample u hz a s) (sample v hy a s)}

def properValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  fixedValues u v hz hy ∪ upperValues u v hz hy

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B)

theorem fixed_subset : fixedValues u v hz hy ⊆ lowerValues u v hz hy := by
  rintro x ⟨nu, L, fl, dl, a, s, _, _, p⟩
  exact ⟨nu, L, fl, dl, a, s, p⟩

theorem proper_closed (h : HasAnchor Z) (t : HasAnchor B) {R : ℝ}
    (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (properValues u v hz hy) := by
  have : Nonempty v.F := anchor_nonempty hy v t
  rintro x (a | a)
  · exact lower_closed hz hy u v g (fixed_subset hz hy u v a)
  · exact upper_bound hz hy u v h t g a

theorem proper_zero (h : HasAnchor Z) (t : HasAnchor B) :
    (0 : ℝ) ∈ lowerBounds (properValues u v hz hy) := by
  apply proper_closed hz hy u v h t
  have st := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  exact subset_closure (show (0 : ℝ) ∈ blockSlopes (plainBlocks Z B) from
      ⟨1, 0, by decide, st.empty 1, by simp⟩)

end ArcOrder
#print axioms ArcOrder.fixedValues
#print axioms ArcOrder.properValues
#print axioms ArcOrder.fixed_subset
#print axioms ArcOrder.proper_closed
#print axioms ArcOrder.proper_zero
