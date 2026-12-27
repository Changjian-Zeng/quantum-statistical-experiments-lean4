import SpcTree

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] {m : ℕ}

omit [DecidableEq D] in
theorem tensor_vanish (A : Fin m → Sq D) (R : Sq D)
    (h : 1 ≤ HitCount R A) (Y : Sq D) (hy : R * Y = Y) :
    SlotTensor A * Tens m Y = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, A i * R = 0 := by
    by_contra! e
    simp [e] at h
  rw [slot_tensor_mul]
  ext x y
  simp only [of_apply,Matrix.zero_apply]
  apply Finset.prod_eq_zero (mem_univ i)
  have he : A i * Y = 0 := by rw [← hy,← Matrix.mul_assoc,hi,Matrix.zero_mul]
  rw [he,Matrix.zero_apply]

omit [DecidableEq D] in
theorem paired_mask [Nonempty T] (P Y : T → Sq D) (hy : ∀ i, P i * Y i = Y i)
    (A : Fin m → Sq D) (h : validWord P (fun _ => 1) A) :
    ∃ b : Fin m → ℕ, (∑ j, b j) < Fintype.card T ∧
    ∀ i, SlotTensor A * Tens m (Y i) = 0 ∨ ∀ j, b j = 0 → P i * A j = A j := by
  obtain ⟨b,hb⟩ := h
  by_cases ht : (∑ j, b j) < Fintype.card T
  · refine ⟨b,ht,fun i => ?_⟩
    exact (hb i).imp (fun e => tensor_vanish A _ e _ (hy i)) And.right
  refine ⟨fun _ => 0,by simpa using (Fintype.card_pos (α := T)),fun i => Or.inl ?_⟩
  apply tensor_vanish A _ _ _ (hy i)
  exact (hb i).resolve_right (fun e => ht (by simpa using e.1))

omit [DecidableEq D] in
theorem tensor_pair (A B : Fin m → Sq D) (hn : (SlotTensor A)ᴴ * SlotTensor B ≠ 0)
    (j : Fin m) : ∃ u v, star ((A j).col u) ⬝ᵥ (B j).col v ≠ 0 := by
  by_contra! e
  apply hn
  rw [slot_tensor_star,slot_tensor_mul]
  ext x y
  simp only [of_apply,Matrix.zero_apply]
  exact Finset.prod_eq_zero (mem_univ j) (e (x j) (y j))

omit [DecidableEq D] in
theorem shared_site (b c : Fin m → ℕ) (h : (∑ j, b j) + (∑ j, c j) < m) :
    ∃ j, b j = 0 ∧ c j = 0 := by
  by_contra! he
  have e : ∑ _ : Fin m, (1:ℕ) ≤ ∑ j, (b j + c j) := Finset.sum_le_sum fun j _ => by
    specialize he j
    omega
  simp [sum_add_distrib] at e
  omega

end SupportCompletion
