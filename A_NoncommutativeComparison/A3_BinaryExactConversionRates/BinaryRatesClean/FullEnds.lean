import CompleteStep
import TraceEnd
import AmpTrace
import PrepBegin

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {s : ℝ}

theorem drop_full {S : J → Sq J} {d : J → ℝ} (p : ProjectionFamily S)
    (st : ∀ j, (S j).trace.re = 1) (hd : ∀ j, 0 < d j) [Nonempty J]
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Full (partialChannel D J) (X ⊗ₖ binEval S (fun j => d j ^ (-s/2))) X s
      (log (∑ j, d j)) := by
  intro I fi di
  refine Point.descend (Γ := partialChannel (I × D) J) hu (Equiv.prodAssoc I D J)
    (Equiv.refl (I × D)) (amp_partial I D J) ?_
  rw [kron_assoc]
  exact drop_point p st hd hs hu ne ((1:Sq I) ⊗ₖ X)

theorem prep_full {Z : Sq J} (j : J) (ha : 0 < ((Zᴴ*Z) j j).re)
    (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Full (prep D j) X (X ⊗ₖ Z) s (log ((Zᴴ*Z) j j).re / s) := by
  intro I fi di
  refine Point.descend (Γ := prep (I × D) j) hu (Equiv.refl (I × D))
    (Equiv.prodAssoc I D J) (amp_prep I D j) ?_
  rw [kron_assoc]
  exact prep_point j ha hu ne ((1:Sq I) ⊗ₖ X)

end JointGrid
#print axioms JointGrid.drop_full
#print axioms JointGrid.prep_full
