import AnchorIdentity
import UpperTables

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

abbrev swapPair (Z : Fin 2 → Sq I) : Fin 2 → Sq I :=
  fun i => Z (Equiv.swap (0 : Fin 2) 1 i)

omit [DecidableEq I] in
theorem swap_state (hz : ∀ i, IsQuantumState (Z i)) : ∀ i, IsQuantumState (swapPair Z i) :=
  fun i => hz (Equiv.swap (0 : Fin 2) 1 i)

theorem swap_exact (h : Exact Z B) : Exact (swapPair Z) (swapPair B) := by
  obtain ⟨Φ, p⟩ := h
  exact ⟨Φ, fun i => p (Equiv.swap (0 : Fin 2) 1 i)⟩

theorem swap_blocks (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) :
    plainBlocks (swapPair Z) (swapPair B) = plainBlocks Z B := by
  funext n m
  apply propext
  constructor
  · rintro ⟨Φ, h⟩
    refine ⟨Φ, fun i => ?_⟩
    have b := h (Equiv.swap (0 : Fin 2) 1 i)
    simp only [swapPair, Equiv.swap_apply_self] at b
    exact b
  · rintro ⟨Φ, h⟩
    exact ⟨Φ, fun i => h (Equiv.swap (0 : Fin 2) 1 i)⟩

theorem swap_closure {R : ℝ} (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ closure (blockSlopes (plainBlocks (swapPair Z) (swapPair B))) := by
  rwa [swap_blocks]

theorem twin_bound (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z)) (v' : Charts (swapPair B))
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    {R : ℝ} (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (upperValues u v hz hy ∪ upperValues u' v' (swap_state hz) (swap_state hy)) := by
  rw [lowerBounds_union]
  exact ⟨upper_bound hz hy u v (anchor_equal h).1 (anchor_equal t).1 g,
    upper_bound (swap_state hz) (swap_state hy) u' v' (anchor_equal h).2 (anchor_equal t).2
      (swap_closure g)⟩

end ArcOrder
#print axioms ArcOrder.swapPair
#print axioms ArcOrder.swap_state
#print axioms ArcOrder.swap_exact
#print axioms ArcOrder.swap_blocks
#print axioms ArcOrder.swap_closure
#print axioms ArcOrder.twin_bound
