import NcManyRestrictTensor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

def manyIn (Q : Type) : Space m U I → Space m (U ⊕ Q) I :=
  Prod.map (fun x => Sum.inl ∘ x) id

omit [Fintype U] [Fintype I] [DecidableEq I] [DecidableEq U] in
theorem many_injective (Q : Type) :
    Function.Injective (manyIn Q : Space m U I → Space m (U ⊕ Q) I) := by
  intro x y he
  have hs := congrArg Prod.snd he
  exact Prod.ext (funext fun i => Sum.inl.inj (congrFun (congrArg Prod.fst he) i))
    hs

scoped notation "ManyInset" => (fun {m : ℕ} {U I : Type} (Q : Type)
    [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [DecidableEq Q]
    (A : Sq (Space m U I)) =>
  BMat (manyIn Q : Space m U I → Space m (U ⊕ Q) I) * A *
    (BMat (manyIn Q : Space m U I → Space m (U ⊕ Q) I))ᴴ)

omit [Fintype Q] in
theorem many_inset_inside (A : Sq (Space m U I)) (x y : Space m U I) :
    ManyInset Q A (manyIn Q x) (manyIn Q y) = A x y := by
  simp [Matrix.mul_apply,(many_injective Q).eq_iff,ite_mul,mul_ite]

omit [Fintype Q] in
theorem many_inset_away (A : Sq (Space m U I)) (x y : Space m (U ⊕ Q) I)
    (ha : x ∉ Set.range (manyIn Q : Space m U I → _) ∨
      y ∉ Set.range (manyIn Q : Space m U I → _)) : ManyInset Q A x y = 0 := by
  have hz (x : Space m (U ⊕ Q) I) (h : x ∉ Set.range (manyIn Q : Space m U I → _))
      (u : Space m U I) : x ≠ manyIn Q u := fun he => h ⟨u,he.symm⟩
  rcases ha with h | h
  · simp [Matrix.mul_apply,hz x h]
  · simp [Matrix.mul_apply,hz y h]

omit [Fintype U] [Fintype Q] [Fintype I] [DecidableEq I] [DecidableEq U] [DecidableEq Q] in
theorem many_in_bad (x : Space m (U ⊕ Q) I) (h : x ∉ Set.range (manyIn Q : Space m U I → _)) :
    ∃ i q, x.1 i = Sum.inr q := by
  by_contra! he
  have hu (i : Fin m) : ∃ u, x.1 i = Sum.inl u := by
    cases hx : x.1 i with
    | inl u => exact ⟨u,rfl⟩
    | inr q => exact (he i q hx).elim
  choose u hu using hu
  exact h ⟨(u,x.2),Prod.ext (funext fun i => (hu i).symm) rfl⟩

omit [Fintype Q] in
theorem many_inset_tensor (Q : Type) [DecidableEq Q] (A : Fin m → Sq U) (P : Sq I) :
    ManyInset Q (FloorTensor A P) =
      FloorTensor (fun i => Inset Q (A i)) P := by
  ext x y
  by_cases hx : x ∈ Set.range (manyIn Q : Space m U I → _)
  · by_cases hy : y ∈ Set.range (manyIn Q : Space m U I → _)
    · obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      rw [many_inset_inside]
      rfl
    · rw [many_inset_away _ _ _ (Or.inr hy)]
      obtain ⟨i,q,hi⟩ := many_in_bad y hy
      simp only [of_apply]
      rw [prod_eq_zero (mem_univ i),mul_zero]
      rw [hi]
      cases x.1 i <;> rfl
  · rw [many_inset_away _ _ _ (Or.inl hx)]
    obtain ⟨i,q,hi⟩ := many_in_bad x hx
    simp only [of_apply]
    rw [prod_eq_zero (mem_univ i),mul_zero]
    rw [hi]
    cases y.1 i <;> rfl

end NoncommutingTargetRates
