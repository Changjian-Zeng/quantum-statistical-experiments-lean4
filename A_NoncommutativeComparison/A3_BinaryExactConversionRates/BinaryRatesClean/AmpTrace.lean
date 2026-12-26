import Amplify
import SlotIndex
import GaugePrep

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge
open scoped Kronecker
set_option maxHeartbeats 1400000

theorem amp_partial (I D J : Type) [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] (T : Sq (I × D × J)) :
    (partialChannel (I × D) J).apply
      (T.submatrix (Equiv.prodAssoc I D J) (Equiv.prodAssoc I D J)) =
      (amp I (partialChannel D J)).apply T := by
  ext ⟨i,a⟩ ⟨k,b⟩ : 1
  rw [amp_apply,partial_apply,partial_apply]
  rfl

theorem prep_entry {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    (j : J) (T : Sq D) (a b : D) (u v : J) :
    (prep D j).apply T (a,u) (b,v) = ((Pi.single j (1:ℂ) : J → ℂ) u * T a b) *
      star ((Pi.single j (1:ℂ) : J → ℂ) v) := by
  simp [prep_apply,Matrix.mul_apply,winLift,Matrix.one_apply,ite_mul,apply_ite (starRingEnd ℂ),mul_ite]

theorem amp_prep (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {J : Type} [Fintype J] [DecidableEq J] (j : J) (T : Sq (I × D)) :
    (prep (I × D) j).apply T = ((amp I (prep D j)).apply T).submatrix
      (Equiv.prodAssoc I D J) (Equiv.prodAssoc I D J) := by
  ext ⟨⟨i,a⟩,u⟩ ⟨⟨k,b⟩,v⟩ : 1
  rw [prep_entry,submatrix_apply,Equiv.prodAssoc_apply,Equiv.prodAssoc_apply,
    amp_apply,prep_entry]
  rfl

end JointGrid
#print axioms JointGrid.amp_partial
#print axioms JointGrid.prep_entry
#print axioms JointGrid.amp_prep