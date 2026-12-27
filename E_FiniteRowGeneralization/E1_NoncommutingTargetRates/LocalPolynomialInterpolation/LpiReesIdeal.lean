import CentralTargetRates

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]

omit [Fintype σ] in
theorem rees_coordinates {s : Finset σ} {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p ∈ (Ideal.span (X '' (s : Set σ)))^k) :
    ∀ a ∈ p.support, k ≤ ∑ i ∈ s, a i := by
  classical
  induction k generalizing p with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy a ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
      obtain ⟨i,hi,hi'⟩ := mem_ideal_span_X_image.mp hy c hc
      simp only [Finsupp.add_apply,sum_add_distrib]
      exact Nat.add_le_add (ih hx b hb)
        ((Nat.one_le_iff_ne_zero.mpr hi').trans (Finset.single_le_sum (f := fun j => c j)
          (fun _ _ => Nat.zero_le _) hi))
    · intro x y hx hy a ha
      exact (mem_union.mp (MvPolynomial.support_add ha)).elim (hx a) (hy a)

omit [Fintype σ] [Fintype ι] in
theorem rees_product_mem (I : Ideal (MvPolynomial σ ℂ)) (g : ι → MvPolynomial σ ℂ)
    (s : Finset ι) (b : ι → ℕ) (hg : ∀ i ∈ s, g i ∈ I) :
    (∏ i ∈ s, g i ^ b i) ∈ I^(∑ i ∈ s, b i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (I := fun i => I^(b i)) (fun i hi => Ideal.pow_mem_pow (hg i hi) _)

theorem rees_convert (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (D : ℕ)
    (F : MvPolynomial (σ ⊕ ι) ℂ)
    (h : ∀ a ∈ F.support, (∑ i : ι, a (.inr i)) = D ∧ D ≤ ∑ i ∈ s, a (.inl i)) :
    aeval (Sum.elim X g) F ∈ (Ideal.span (Set.range g))^D *
      (Ideal.span (X '' (s : Set σ)))^D := by
  classical
  rw [F.as_sum,map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type]
  obtain ⟨hu,hx⟩ := h a ha
  refine Ideal.mul_mem_left _ _ ?_
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [mul_comm _ (∏ i, g i ^ a (.inr i))]
  refine Ideal.mul_mem_mul ?_ ?_
  · rw [← hu]
    exact rees_product_mem _ g univ (fun i => a (.inr i)) (fun i _ => Ideal.subset_span (Set.mem_range_self i))
  · apply Ideal.pow_le_pow_right hx
    rw [← Finset.prod_mul_prod_compl s]
    exact Ideal.mul_mem_right _ _ (rees_product_mem _ X s (fun i => a (.inl i)) (fun i hi =>
      Ideal.subset_span (Set.mem_image_of_mem X hi)))

end LocalPolynomialInterpolation
