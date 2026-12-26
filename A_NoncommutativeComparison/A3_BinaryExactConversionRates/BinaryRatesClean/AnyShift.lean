import PositiveOrder
import ShiftBound

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

theorem partial_shift {L : Type} {w : L → ℝ} (hw : OpenPowers w) {P : L → Prop}
    {X Y : Packet L} {Φ : CPTPMap X.D Y.D}
    (h : ∀ i, P i → Full Φ (X.val i) (Y.val i) (w i) 0) :
    ∃ x : L → ℝ, (∀ i, P i → x i = 0) ∧ Across w X.val (shiftBy w x Y).val := by
  have b (i : L) : ∃ t : ℝ, (P i → t = 0) ∧ Full Φ (X.val i) (Y.val i) (w i) t := by
    by_cases e : P i
    · exact ⟨0, fun _ => rfl, h i e⟩
    · obtain ⟨lo,hi,ne⟩ := hw i
      have k : ∃ t : ℝ, Full Φ (X.val i) (Y.val i) (w i) t := by
        rcases lt_or_gt_of_ne ne with a|a
        · exact negative_bound Φ lo a (X.hp i) (Y.hp i)
        · exact positive_bound Φ a hi (X.hp i) (Y.hp i)
      obtain ⟨t,ht⟩ := k
      exact ⟨t, fun p => (e p).elim, ht⟩
  choose x a c using b
  exact ⟨x, a, Φ, fun i => (full_scale (hw i).2.1).mpr (c i)⟩

end SingleSign

#print axioms SingleSign.partial_shift
