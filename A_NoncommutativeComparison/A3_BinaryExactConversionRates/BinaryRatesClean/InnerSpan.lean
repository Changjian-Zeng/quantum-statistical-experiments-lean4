import InnerSlot
import FlattenSlot
import WordPower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix
set_option maxHeartbeats 1600000

variable {L α : Type} [Fintype α] [DecidableEq α]

theorem inner_expansion (X : Packet L) (c : Equiv.Perm α → ℂ)
    (β : Type) [Fintype β] [DecidableEq β] :
    flatten X α β (wpow β (∑ π, c π • slotRep X α π)) =
      ∑ σ : β → Equiv.Perm α, (∏ b, c (σ b)) • slotRep X (β × α) (innerPerm σ) := by
  ext x y : 1
  let e : (words X (β × α)).D ≃ (β → (words X α).D) := Equiv.curry β α X.D
  change (∏ b, (∑ π, c π • slotRep X α π) (e x b) (e y b)) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum (fun b π => c π * slotRep X α π (e x b) (e y b))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, ← inner_slot X σ]
  rfl

theorem inner_span {X : Packet L} {P : Sq (words X α).D} (p : P ∈ SlotSpan X α)
    (β : Type) [Fintype β] [DecidableEq β] :
    flatten X α β (wpow β P) ∈ SlotSpan X (β × α) := by
  obtain ⟨c, rfl⟩ := slot_coefficients p
  rw [inner_expansion]
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨innerPerm σ, rfl⟩

end ExteriorPowers

#print axioms ExteriorPowers.inner_expansion
#print axioms ExteriorPowers.inner_span
