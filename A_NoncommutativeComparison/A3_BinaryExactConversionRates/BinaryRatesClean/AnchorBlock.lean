import ArcAnchorState

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

omit [DecidableEq I] in
theorem anchor_block (_hz : ∀ i, IsQuantumState (Z i)) (h : HasAnchor Z) (n : ℕ) :
    HasAnchor (fcBlock Z n) :=
  tensor_range_mono h n

theorem anchor_exact (hz : ∀ i, IsQuantumState (Z i)) (h : HasAnchor Z) (p : Exact Z B) :
    HasAnchor B := by
  obtain ⟨Φ, e⟩ := p
  have q := channel_range_mono Φ (hz 0).1 (hz 1).1 h
  rw [e, e] at q
  exact q

theorem anchor_compressed (hz : ∀ i, IsQuantumState (Z i)) (h : HasAnchor Z) (n : ℕ) :
    HasAnchor (WordFixed.compressed Z n) :=
  anchor_exact (fcBlock_state hz n) (anchor_block hz h n) (word_exact Z n).1

end ArcOrder
#print axioms ArcOrder.anchor_block
#print axioms ArcOrder.anchor_exact
#print axioms ArcOrder.anchor_compressed
