import MatrixAlternatives

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- Unmarked mass in each input row, with private orthogonal flags. -/
def fcRows (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2) : Sq (I ⊕ Fin 2) :=
  Matrix.fromBlocks ((p i : ℂ) • X i) 0 0 (((1-p i : ℝ) : ℂ) • Matrix.single i i 1)

/-- A common channel with a separate domination requirement in each row. -/
def FcFits (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (p : Fin 2 → ℝ) : Prop :=
  ∃ Φ : CPTPMap I G, ∀ i, LoewnerLE ((p i : ℂ) • Φ.apply (X i)) (Y i)

end QuantumCommon
