import LpiGlueMass

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

variable [Fintype σ] [Fintype ι]

theorem glue_split (I : T → Ideal Poly) (J : Ideal Poly) (s : Finset T)
    (g : ι → Poly) {e n l : ℕ} (hg : ∀ u, (g u).IsHomogeneous e)
    (ht : ∀ u i, i ∈ s → g u ∈ I i ∨ g u ∈ J)
    {A : ℝ} (hA : 1 ≤ A) (hm : ∀ i, Mass (Scale 1) (g i) ≤ A)
    (F : MvPolynomial (σ ⊕ ι) ℂ)
    (hf : ∀ a ∈ F.support, (∑ i : ι, a (.inr i)) = 2*l ∧
      (∑ i : σ, a (.inl i)) + e * (2*l) = n) :
    ∃ r : Poly, r.IsHomogeneous n ∧
        Mass (Scale 1) r ≤ A^(2*l)*Mass (Scale 1) F ∧
        (∀ i ∈ s, r ∈ (I i)^l) ∧ aeval (Sum.elim X g) F-r ∈ J^l := by
  classical
  let q (a : σ ⊕ ι →₀ ℕ) := aeval (R := ℂ) (Sum.elim X g) (monomial a (F.coeff a))
  let z (a : σ ⊕ ι →₀ ℕ) := if q a ∈ J^l then (0 : Poly) else q a
  refine ⟨∑ a ∈ F.support, z a,?_,?_,?_,?_⟩
  · refine IsHomogeneous.sum _ _ _ (fun a ha => ?_)
    unfold z
    split
    · exact isHomogeneous_zero _ _ _
    exact glue_term_homogeneous _ _ _ hg (hf a ha).1 (hf a ha).2
  · apply (mass_sum (scale_nn (by norm_num)) _ _).trans
    dsimp only
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    simp only [one_pow,mul_one]
    unfold z
    split
    · simpa using (show 0 ≤ A^(2*l)*‖F.coeff a‖ by positivity)
    simpa only [q,one_pow,mul_one] using glue_term_mass g a (F.coeff a) hm (hf a ha).1
  · intro i hi
    apply Ideal.sum_mem
    intro a ha
    unfold z
    split
    · exact Ideal.zero_mem _
    next h =>
      exact (glue_alt_term (I i) J _ a (F.coeff a) (fun u => ht u i hi)
        (hf a ha).1).resolve_right h
  have he : aeval (Sum.elim X g) F = ∑ a ∈ F.support, q a := by
    conv_lhs => rw [F.as_sum,map_sum]
  rw [he,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro a _
  unfold z
  split
  · next h => rwa [sub_zero]
  rw [sub_self]
  exact Ideal.zero_mem _

end LocalPolynomialInterpolation
