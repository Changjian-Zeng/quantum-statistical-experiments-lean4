import CancelSum
import SumChannel

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {D F O G : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype O] [DecidableEq O] [Fintype G] [DecidableEq G]
    {s : ℝ} {X : Sq D} {Y : Sq O} {W : Sq F} {Z : Sq G}
    {Φ : CPTPMap D O} {Ψ : CPTPMap F G}

theorem full_sum (a : Full Φ X Y s 0) (b : Full Ψ W Z s 0) (hu : s < 1) :
    Full (sumChannel Φ Ψ) (fromBlocks X 0 0 W) (fromBlocks Y 0 0 Z) s 0 := by
  apply (test_iff hu).mpr
  intro I _ _ H hh
  let e := (Equiv.prodSumDistrib I D F).symm
  let f := Equiv.prodSumDistrib I O G
  let T := H.submatrix e e
  have ha : T.toBlocks₁₁.PosSemidef := (hh.submatrix e).submatrix Sum.inl
  have hb : T.toBlocks₂₂.PosSemidef := (hh.submatrix e).submatrix Sum.inr
  have ca := (test_iff hu).mp a I _ ha
  have cb := (test_iff hu).mp b I _ hb
  have eq : (amp I (sumChannel Φ Ψ)).apply H =
      (fromBlocks ((amp I Φ).apply T.toBlocks₁₁) 0 0
        ((amp I Ψ).apply T.toBlocks₂₂)).submatrix f f := by
    rw [← sum_amp Φ Ψ H]
    ext i j : 1
    simp [f]
  rw [eq, input_form ((amp I Φ).apply_posSemidef ha) ((amp I Ψ).apply_posSemidef hb)]
  refine Signed.trans ?_ (output_form (Y := X) (W := W) hh hu)
  exact ⟨fun hs => add_le_add (ca.1 hs) (cb.1 hs),
    fun hs => add_le_add (ca.2 hs) (cb.2 hs)⟩

end JointLift
#print axioms JointLift.full_sum
