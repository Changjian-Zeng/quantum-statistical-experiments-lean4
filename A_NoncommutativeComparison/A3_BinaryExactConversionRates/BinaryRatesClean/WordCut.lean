import WordSource
import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent
open RegularBridge (CutPair cutColumn basisK)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I} {n : ℕ}

theorem word_cut (hz : ∀ i, IsQuantumState (Z i))
    (u : Charts Z) (w : Charts (WordFixed.compressed Z n))
    {D : Type} [Fintype D] [DecidableEq D] {P : Matrix (Fin n → I) D ℂ}
    (hp : Pᴴ * P = 1) (he : P * Pᴴ = tensorPowerMat (u.H * u.Hᴴ) n) :
    CutPair (fcBlock Z n) (WordFixed.compressed Z n) w.H
      (cutColumn (basisK (wordBasis I n)) P w.H) := by
  refine ⟨wordBasis I n, P, word_ortho I n, word_one I n, ?_, ?_, ?_, rfl, hp, ?_, rfl⟩
  · intro A B ha hb
    exact word_span.mpr ((arcOrbit I n).mul_mem (word_span.mp ha) (word_span.mp hb))
  · intro A ha
    exact word_span.mpr ((arcOrbit I n).star_mem' (word_span.mp ha))
  · intro i
    exact word_span.mpr (arcOrbit_tensor (Z i) n)
  · intro l
    rw [he, Matrix.mul_assoc _ w.H]
    exact (word_common hz u w l).symm

theorem word_cut_rect (hz : ∀ i, IsQuantumState (Z i))
    (u : Charts Z) (w : Charts (WordFixed.compressed Z n)) :
    CutPair (fcBlock Z n) (WordFixed.compressed Z n) w.H
      (cutColumn (basisK (wordBasis I n)) (rect u.H n) w.H) := by
  apply word_cut hz u w (rect_isometry u.hi n)
  rw [rect_star, rect_mul]
  rfl

end WordFixed

#print axioms WordFixed.word_cut
#print axioms WordFixed.word_cut_rect
