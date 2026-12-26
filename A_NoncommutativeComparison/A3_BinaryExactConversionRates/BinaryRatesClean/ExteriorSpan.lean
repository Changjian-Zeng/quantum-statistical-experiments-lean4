import ExteriorValue
import SlotSpan

noncomputable section
namespace TraceStates
open JointGrid CongruentForms QCert Matrix

variable {L : Type} {v : L → ℝ} {g : Packet L → ℝ}

theorem alt_span (X : Packet L) (n : ℕ) :
    altMean (slotRep X (Fin n)) ∈ SlotSpan X (Fin n) := by
  unfold altMean
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro π _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨π, rfl⟩

theorem exterior_unique [Fintype L] (r : Ordinary v g) {X : Packet L} {A B : ℕ → Packet L}
    (a : Exterior X A) (b : Exterior X B) (n : ℕ) : g (A n) = g (B n) := by
  obtain ⟨U, i, p, u⟩ := a n
  obtain ⟨V, j, q, w⟩ := b n
  exact Complex.ofReal_injective ((evaluate_frame r u i p).symm.trans (evaluate_frame r w j q))

theorem slot_span_star {X : Packet L} {α : Type} [Fintype α] [DecidableEq α]
    {P : Sq (words X α).D} (h : P ∈ SlotSpan X α) : Pᴴ ∈ SlotSpan X α := by
  unfold SlotSpan at h
  induction h using Submodule.span_induction with
  | mem T q =>
    obtain ⟨π, rfl⟩ := q
    have eq : (slotRep X α π)ᴴ = slotRep X α π⁻¹ :=
      (Matrix.inv_eq_left_inv (slot_iso X π)).symm.trans
        (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one]))
    exact Submodule.subset_span ⟨π⁻¹, eq.symm⟩
  | zero =>
    rw [conjTranspose_zero]
    exact Submodule.zero_mem _
  | add T U _ _ ht hu =>
    rw [conjTranspose_add]
    exact Submodule.add_mem _ ht hu
  | smul c T _ ht =>
    rw [conjTranspose_smul]
    exact Submodule.smul_mem _ _ ht

end TraceStates
#print axioms TraceStates.alt_span
#print axioms TraceStates.exterior_unique
#print axioms TraceStates.slot_span_star
