import LpiGlueTerms

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_variable (i : σ) : Mass (Scale 1) (X i : Poly) = 1 := by
  change Mass (Scale 1) (monomial (Finsupp.single i 1) (1 : ℂ)) = 1
  rw [mass_single]
  simp

variable [Fintype σ] [Fintype ι]

theorem glue_term_mass (g : ι → Poly) (a : σ ⊕ ι →₀ ℕ) (z : ℂ) {D : ℕ}
    {A : ℝ} (hg : ∀ i, Mass (Scale 1) (g i) ≤ A) (ha : (∑ i : ι, a (.inr i)) = D) :
    Mass (Scale 1) ((aeval (R := ℂ) (Sum.elim X g)) (monomial a z)) ≤ A^D * ‖z‖ := by
  have h := (by norm_num : (0:ℝ) ≤ 1)
  have hmass := mass_nonneg (scale_nn (σ := σ) h)
  have hx : Mass (Scale 1) (∏ i : σ, (X i : Poly)^a (.inl i)) ≤ 1 := by
    apply (mass_prod h _ _).trans
    conv_rhs => rw [← Finset.prod_const_one (s := (univ : Finset σ))]
    apply Finset.prod_le_prod₀ (fun i _ => hmass _)
    intro i _
    apply (mass_pow h _ _).trans
    rw [glue_variable,one_pow]
  have hy : Mass (Scale 1) (∏ i : ι, g i^a (.inr i)) ≤ A^D := by
    apply (mass_prod h _ _).trans
    rw [← ha,← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hmass _) (fun i _ =>
      (mass_pow h _ _).trans (pow_le_pow_left₀ (hmass _) (hg i) _))
  rw [glue_eval_term,mul_comm (A^D)]
  apply (mass_product (scale_nn h) (scale_mul _) _ _).trans
  rw [mass_const]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mass_product (scale_nn h) (scale_mul _) _ _).trans
  simpa only [one_mul] using mul_le_mul hx hy (hmass _) h

end LocalPolynomialInterpolation
