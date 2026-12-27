import ChKrausLift

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

scoped notation "OccupSpan" =>
  (fun (D : Type) {J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
    (P : Matrix J J ℂ) (d : ℕ) =>
    Submodule.span ℂ (Set.ofPred (fun M : Matrix (D → J) (D → J) ℂ =>
      ∃ A : Finset D, Finset.card A ≤ d ∧ M = OccupQ P A)))

omit [Fintype J] in
theorem occup_q_mem (P : Matrix J J ℂ) (S : Finset D) {d : ℕ} (h : S.card ≤ d) :
    OccupQ P S ∈ OccupSpan D P d := Submodule.subset_span ⟨S,h,rfl⟩

omit [Fintype J] in
theorem occup_span_mono (P : Matrix J J ℂ) {d k : ℕ} (h : d ≤ k) :
    OccupSpan D P d ≤ OccupSpan D P k := by
  apply Submodule.span_mono
  rintro M ⟨S,hs,he⟩
  exact ⟨S,hs.trans h,he⟩

theorem occup_span_mul (hp : P * P = P)
    {M N : Matrix (D → J) (D → J) ℂ} {d k : ℕ}
    (hm : M ∈ OccupSpan D P d) (hn : N ∈ OccupSpan D P k) :
    M * N ∈ OccupSpan D P (d+k) := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x*y ∈ OccupSpan D P (d+k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hn
  · rintro _ _ ⟨S,hs,rfl⟩ ⟨T,ht,rfl⟩
    rw [occup_q_union hp]
    exact occup_q_mem _ _ ((card_union_le _ _).trans (Nat.add_le_add hs ht))
  · intro y _
    rw [Matrix.zero_mul]
    exact Submodule.zero_mem _
  · intro x _
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ hx hy
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hy hz
  · intro r x y _ _ h
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ _ h
  · intro r x y _ _ h
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ h

theorem Low.occup_span (hp : P * P = P) {d : ℕ} {f : Finset D → ℝ}
    (hf : Low d f) : OccupSum P f ∈ OccupSpan D P d := by
  induction hf with
  | const c =>
    have he : OccupSum P (fun _ : Finset D => c) = (c:ℂ) • OccupQ P (∅ : Finset D) := by
      dsimp only
      rw [← Finset.smul_sum,occup_total]
      simp only [notMem_empty,ite_false,occup_tensor_one]
    rw [he]
    exact Submodule.smul_mem _ _ (occup_q_mem _ _ (by simp))
  | slot j =>
    have he := occup_q_mem P ({j} : Finset D) (d := 1) (by simp)
    rw [occup_q_span hp] at he
    simpa only [singleton_subset_iff] using he
  | add _ _ ih ig =>
    have he := Submodule.add_mem _ ih ig
    dsimp only at he ⊢
    simp only [Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
    exact he
  | mul _ _ ih ig =>
    rw [← occup_sum_prod hp]
    exact occup_span_mul hp ih ig
  | mono _ h ih => exact occup_span_mono P h ih

end ChebyshevSelector
