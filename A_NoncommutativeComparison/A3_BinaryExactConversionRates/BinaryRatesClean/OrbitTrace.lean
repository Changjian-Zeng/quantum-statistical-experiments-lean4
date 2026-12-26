import SplitBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D O F : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F]

theorem split_lift_trace (I : Type) [Fintype I] [DecidableEq I]
    (Φ : CPTPMap (D ⊕ F) (O ⊕ F)) (Z : Sq (I × F)) :
    ((liftCP I (splitU Φ)).apply Z).trace + ((liftCP I (splitV Φ)).apply Z).trace = Z.trace := by
  have tr {M : Type} [Fintype M] (A : Sq (I × M)) :
      A.trace = ∑ i, (A.submatrix (Prod.mk i) (Prod.mk i)).trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    rfl
  rw [tr, tr, tr Z, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [liftCP_block, liftCP_block, split_trace_right]

theorem split_contraction (I : Type) [Fintype I] [DecidableEq I]
    (Φ : CPTPMap (D ⊕ F) (O ⊕ F)) (Z : Sq (I × F)) (hz : Z.PosSemidef) :
    ((liftCP I (splitV Φ)).apply Z).trace.re ≤ Z.trace.re := by
  rw [← split_lift_trace I Φ Z, Complex.add_re]
  exact le_add_of_nonneg_left
    (Complex.nonneg_iff.mp ((liftCP I (splitU Φ)).apply_posSemidef hz).trace_nonneg).1

variable {L : CPMap D O} {R : CPMap D F} {U : CPMap F O}

theorem amp_add_comp (I : Type) [Fintype I] [DecidableEq I] {C : CPTPMap D O}
    (h : ∀ X, C.apply X = L.apply X + U.apply (R.apply X)) (X : Sq (I × D)) :
    (amp I C).apply X = (liftCP I L).apply X +
      (liftCP I U).apply ((liftCP I R).apply X) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [amp_apply, h, Matrix.add_apply, Matrix.add_apply, liftCP_apply, liftCP_apply, liftCP_block]

theorem liftCP_add_comp (I : Type) [Fintype I] [DecidableEq I] {C : CPMap D O}
    (h : ∀ X, C.apply X = L.apply X + U.apply (R.apply X)) (X : Sq (I × D)) :
    (liftCP I C).apply X = (liftCP I L).apply X +
      (liftCP I U).apply ((liftCP I R).apply X) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [liftCP_apply, h, Matrix.add_apply, Matrix.add_apply, liftCP_apply, liftCP_apply,
    liftCP_block]

end JointLift
#print axioms JointLift.split_lift_trace
#print axioms JointLift.split_contraction
#print axioms JointLift.amp_add_comp
#print axioms JointLift.liftCP_add_comp
