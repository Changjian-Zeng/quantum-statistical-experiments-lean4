import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L α : Type} [Fintype α] [DecidableEq α] {X : Packet L}

theorem slot_coefficients {P : Sq (words X α).D} (p : P ∈ SlotSpan X α) :
    ∃ c : Equiv.Perm α → ℂ, P = ∑ σ, c σ • slotRep X α σ := by
  unfold SlotSpan at p
  induction p using Submodule.span_induction with
  | mem T h =>
    obtain ⟨π, rfl⟩ := h
    refine ⟨fun σ => if σ = π then 1 else 0, ?_⟩
    simp [ite_smul]
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add T U _ _ ht hu =>
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := hu
    exact ⟨fun σ => a σ + b σ, by simp only [add_smul, Finset.sum_add_distrib]⟩
  | smul z T _ ht =>
    obtain ⟨a, rfl⟩ := ht
    exact ⟨fun σ => z * a σ, by simp only [Finset.smul_sum, mul_smul]⟩

theorem slot_mul {P Q : Sq (words X α).D} (p : P ∈ SlotSpan X α) (q : Q ∈ SlotSpan X α) :
    P * Q ∈ SlotSpan X α := by
  obtain ⟨a, rfl⟩ := slot_coefficients p
  obtain ⟨b, rfl⟩ := slot_coefficients q
  rw [Finset.sum_mul_sum]
  apply Submodule.sum_mem
  intro π _
  apply Submodule.sum_mem
  intro σ _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨π * σ, rfl⟩

end ExteriorPowers

#print axioms ExteriorPowers.slot_coefficients
#print axioms ExteriorPowers.slot_mul
