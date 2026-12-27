import LpiGlueProduct

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_expansion [Fintype σ] {τ : Type} [Fintype τ]
    (I : T → Ideal Poly) (J : Ideal Poly) (F : T → τ → Poly)
    (hf : ∀ t u, (F t u).IsHomogeneous 1)
    (ht : ∀ t u, F t u ∈ I t ∨ F t u ∈ J) (s : Finset T) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Poly),
      (∀ u, (g u).IsHomogeneous s.card) ∧ (∀ u i, i ∈ s → g u ∈ I i ∨ g u ∈ J) ∧
      Ideal.span (Set.range g) = ∏ i ∈ s, Ideal.span (Set.range (F i)) ∧
      ∃ c : ℕ, 1 ≤ c ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ (n D : ℕ) (p : Poly), p.IsHomogeneous n →
        (∀ i ∈ s, p ∈ (Ideal.span (Set.range (F i)))^(c*D)) →
        ∃ Q : MvPolynomial (σ ⊕ ι) ℂ, aeval (Sum.elim X g) Q = p ∧
          (∀ a ∈ Q.support, (∑ i : ι, a (.inr i)) = D ∧
            (∑ i : σ, a (.inl i)) + s.card*D = n) ∧
          Mass (Scale 1) Q ≤ A^(n+D+1)*Mass (Scale 1) p := by
  obtain ⟨ι,inst,g,hg,hu,hg',c,hc,hmem⟩ := glue_product I J F hf ht s
  obtain ⟨A,hA,ha⟩ := rees_expansion g hg
  exact ⟨ι,inst,g,hg,hu,hg',c,hc,A,hA,
    fun n D p he hp => ha n D p he (hmem n D p he hp)⟩

theorem glue_power [Fintype σ] {τ : Type} [Fintype τ] (s : Finset T) (F : T → τ → Poly)
    (hf : ∀ t u, (F t u).IsHomogeneous 1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (n D : ℕ) (p : Poly), p.IsHomogeneous n →
      (∀ i ∈ s, p ∈ (Ideal.span (Set.range (F i)))^(c*D)) →
      p ∈ (∏ i ∈ s, Ideal.span (Set.range (F i)))^D := by
  obtain ⟨_,_,_,_,_,he,c,hc,hmem⟩ :=
    glue_product (fun t => Ideal.span (Set.range (F t))) ⊥ F hf
      (fun t u => Or.inl (Ideal.subset_span (Set.mem_range_self u))) s
  rw [he] at hmem
  exact ⟨c,hc,hmem⟩

theorem glue_power_expansion [Fintype σ] [Fintype ι] {τ : Type} [Fintype τ]
    (s : Finset T) (F : T → τ → Poly) (hf : ∀ t u, (F t u).IsHomogeneous 1)
    (g : ι → Poly) (hg : ∀ i, (g i).IsHomogeneous s.card)
    (ht : Ideal.span (Set.range g) = ∏ i ∈ s, Ideal.span (Set.range (F i))) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ (n D : ℕ) (p : Poly), p.IsHomogeneous n →
      (∀ i ∈ s, p ∈ (Ideal.span (Set.range (F i)))^(c*D)) →
      ∃ Q : MvPolynomial (σ ⊕ ι) ℂ, aeval (Sum.elim X g) Q = p ∧
        (∀ a ∈ Q.support, (∑ i : ι, a (.inr i)) = D ∧
          (∑ i : σ, a (.inl i)) + s.card*D = n) ∧
        Mass (Scale 1) Q ≤ A^(n+D+1)*Mass (Scale 1) p := by
  obtain ⟨c,hc,h⟩ := glue_power s F hf
  obtain ⟨A,hA,ha⟩ := rees_expansion g hg
  rw [← ht] at h
  exact ⟨c,hc,A,hA,fun n D p he hp => ha n D p he (h n D p he hp)⟩

end LocalPolynomialInterpolation
