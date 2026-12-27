import LpiGlueIntersect

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_product {τ : Type} [Fintype τ]
    [Fintype σ]
    (I : T → Ideal Poly) (J : Ideal Poly) (F : T → τ → Poly)
    (hf : ∀ t u, (F t u).IsHomogeneous 1)
    (ht : ∀ t u, F t u ∈ I t ∨ F t u ∈ J) (s : Finset T) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Poly),
      (∀ u, (g u).IsHomogeneous s.card) ∧ (∀ u i, i ∈ s → g u ∈ I i ∨ g u ∈ J) ∧
      Ideal.span (Set.range g) = ∏ i ∈ s, Ideal.span (Set.range (F i)) ∧
      ∃ c : ℕ, 1 ≤ c ∧ ∀ (n D : ℕ) (p : Poly), p.IsHomogeneous n →
      (∀ i ∈ s, p ∈ (Ideal.span (Set.range (F i)))^(c*D)) →
      p ∈ (Ideal.span (Set.range g))^D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : Ideal.span (Set.range (fun _ : Unit => (1 : Poly))) = 1 := by
      rw [Set.range_const,Ideal.span_singleton_one,Ideal.one_eq_top]
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => isHomogeneous_one _ _,by simp,?_,1,le_rfl,?_⟩
    · rw [h,prod_empty]
    intro n D p _ _
    rw [h,one_pow,Ideal.one_eq_top]
    exact Submodule.mem_top
  | @insert t s hts ih =>
    obtain ⟨ι,inst,g,hg,hu,hg',d,hd,hmem⟩ := ih
    obtain ⟨c,hc,h⟩ := glue_intersect g s.card hg (F t) (hf t)
    refine ⟨ι × τ,inferInstance,fun z => g z.1 * F t z.2,?_,?_,?_,max d c,
      hd.trans (le_max_left _ _),?_⟩
    · intro u
      rw [card_insert_of_notMem hts]
      exact (hg _).mul (hf _ _)
    · intro u i hi
      rcases mem_insert.mp hi with rfl|hi
      · rcases ht _ u.2 with h|h
        · exact Or.inl (Ideal.mul_mem_left _ _ h)
        exact Or.inr (Ideal.mul_mem_left _ _ h)
      rcases hu u.1 i hi with h|h
      · exact Or.inl (Ideal.mul_mem_right _ _ h)
      exact Or.inr (Ideal.mul_mem_right _ _ h)
    · rw [← glue_cross,hg',prod_insert hts,mul_comm]
    intro n D p he hp
    rw [← glue_cross]
    refine h n D p he (hmem n D p he (fun i hi => ?_)) ?_
    · exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (le_max_left _ _))
        (hp i (mem_insert_of_mem hi))
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (le_max_right _ _))
      (hp t (mem_insert_self t s))

end LocalPolynomialInterpolation
