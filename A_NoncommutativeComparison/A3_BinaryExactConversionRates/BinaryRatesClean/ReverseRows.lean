import LiftDefs

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory

def reverseRows {I : Type} (Z : Fin 2 → Sq I) : Fin 2 → Sq I := ![Z 1, Z 0]

theorem reverse_block {I : Type} (Z : Fin 2 → Sq I) (n : ℕ) :
    reverseRows (fcBlock Z n) = fcBlock (reverseRows Z) n := by
  funext i
  fin_cases i <;> rfl

theorem reverse_twice {I : Type} (Z : Fin 2 → Sq I) : reverseRows (reverseRows Z) = Z := by
  funext i
  fin_cases i <;> rfl

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

omit [DecidableEq I] in
theorem reverse_state (hz : ∀ i, IsQuantumState (Z i)) :
    ∀ i, IsQuantumState (reverseRows Z i) := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 0

theorem reverse_exact (h : Exact Z Y) : Exact (reverseRows Z) (reverseRows Y) := by
  obtain ⟨Φ,f⟩ := h
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · exact f 1
  · exact f 0

theorem reverse_blocks (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :
    plainBlocks (reverseRows Z) (reverseRows Y) = plainBlocks Z Y := by
  funext n m
  apply propext
  change Exact (fcBlock (reverseRows Z) n) (fcBlock (reverseRows Y) m) ↔
    Exact (fcBlock Z n) (fcBlock Y m)
  rw [← reverse_block, ← reverse_block]
  exact ⟨fun h => by simpa only [reverse_twice] using reverse_exact h, reverse_exact⟩

end AnchorLift
#print axioms AnchorLift.reverseRows
#print axioms AnchorLift.reverse_block
#print axioms AnchorLift.reverse_twice
#print axioms AnchorLift.reverse_state
#print axioms AnchorLift.reverse_exact
#print axioms AnchorLift.reverse_blocks
