import NobExWeights

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype T] [DecidableEq T] {L : ℕ}

theorem choose_excess (l : ℕ) :
    ∃ f : (Fin L → Unit ⊕ T) → Unit ⊕ T,
      (∀ w i, f w = .inr i → l < (univ.filter (fun j => w j = Sum.inr i)).card) ∧
      (∀ w, f w = .inl () → massCount w ≤ Fintype.card T * l) := by
  have step (w : Fin L → Unit ⊕ T) : ∃ a : Unit ⊕ T,
      (∀ i, a = .inr i → l < (univ.filter (fun j => w j = Sum.inr i)).card) ∧
      (a = .inl () → massCount w ≤ Fintype.card T * l) := by
    by_cases h : ∃ i, l < (univ.filter (fun j => w j = Sum.inr i)).card
    · obtain ⟨i,hi⟩ := h
      exact ⟨.inr i,by simpa using hi,by simp⟩
    push Not at h
    refine ⟨.inl (),by simp,fun _ => ?_⟩
    apply le_trans (Finset.sum_le_sum (s := univ) (fun i _ => h i))
    simp
  choose f h k using step
  exact ⟨f,h,k⟩

end NonorthogonalBalancing
