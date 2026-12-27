import LpiGlueSpan

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_mono_prod (I : Ideal Poly) (s : Finset ι) (g : ι → Poly) (a : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ I^(a i)) : ∏ i ∈ s, g i ∈ I^(∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Ideal.mul_mem_mul (h _ (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem glue_alt_prod (I J : Ideal Poly) (s : Finset ι) (g : ι → Poly) (a : ι → ℕ) {l : ℕ}
    (h : ∀ i, g i ∈ I ∨ g i ∈ J) (ha : (∑ i ∈ s, a i) = 2*l) :
    (∏ i ∈ s, g i^(a i)) ∈ I^l ∨ (∏ i ∈ s, g i^(a i)) ∈ J^l := by
  classical
  let b := fun i => if g i ∈ I then a i else 0
  let c := fun i => if g i ∈ I then 0 else a i
  have hk : (∑ i ∈ s, b i) + (∑ i ∈ s, c i) = 2*l := by
    rw [← sum_add_distrib,← ha]
    exact sum_congr rfl (fun i _ => by simp [b,c]; split <;> simp)
  by_cases hl : l ≤ ∑ i ∈ s, b i
  · left
    refine Ideal.pow_le_pow_right hl (glue_mono_prod I s _ b ?_)
    intro i _
    by_cases ht : g i ∈ I
    · rw [show b i = a i from ite_eq_left ht]
      exact Ideal.pow_mem_pow ht _
    rw [show b i = 0 from ite_eq_right ht,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  right
  refine Ideal.pow_le_pow_right (by omega : l ≤ ∑ i ∈ s, c i) (glue_mono_prod J s _ c ?_)
  intro i _
  by_cases ht : g i ∈ I
  · rw [show c i = 0 from ite_eq_left ht,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  rw [show c i = a i from ite_eq_right ht]
  exact Ideal.pow_mem_pow ((h i).resolve_left ht) _

variable [Fintype σ] [Fintype ι]

theorem glue_eval_term (g : ι → Poly) (a : σ ⊕ ι →₀ ℕ) (z : ℂ) :
    (aeval (R := ℂ) (Sum.elim X g)) (monomial a z) =
      C z * ((∏ i : σ, X i ^ a (.inl i)) * ∏ i : ι, g i ^ a (.inr i)) := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_sum_type]
  rfl

theorem glue_alt_term (I J : Ideal Poly) (g : ι → Poly) (a : σ ⊕ ι →₀ ℕ) (z : ℂ)
    {l : ℕ} (h : ∀ i, g i ∈ I ∨ g i ∈ J) (ha : (∑ i : ι, a (.inr i)) = 2*l) :
    (aeval (R := ℂ) (Sum.elim X g)) (monomial a z) ∈ I^l ∨
      (aeval (R := ℂ) (Sum.elim X g)) (monomial a z) ∈ J^l := by
  rw [glue_eval_term,← mul_assoc]
  rcases glue_alt_prod I J univ g (fun i => a (.inr i)) h ha with h|h
  · exact Or.inl (Ideal.mul_mem_left _ _ h)
  exact Or.inr (Ideal.mul_mem_left _ _ h)

theorem glue_term_homogeneous (g : ι → Poly) (a : σ ⊕ ι →₀ ℕ) (z : ℂ) {e n D : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) (ha : (∑ i : ι, a (.inr i)) = D)
    (hb : (∑ i : σ, a (.inl i)) + e*D = n) :
    ((aeval (R := ℂ) (Sum.elim X g)) (monomial a z)).IsHomogeneous n := by
  rw [glue_eval_term]
  have hx := IsHomogeneous.prod univ (fun i : σ => (X i : Poly)^a (.inl i))
    (fun i => 1 * a (.inl i)) (fun i _ => (isHomogeneous_X _ _).pow _)
  have hy := IsHomogeneous.prod univ (fun i : ι => g i^a (.inr i))
    (fun i => e * a (.inr i)) (fun i _ => (hg i).pow _)
  simpa only [one_mul,← Finset.mul_sum,ha,hb,zero_add] using
    (isHomogeneous_C σ z).mul (hx.mul hy)

end LocalPolynomialInterpolation
