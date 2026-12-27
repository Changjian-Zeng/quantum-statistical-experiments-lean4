import LpiReesBase

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

scoped notation "ReesWord" => (fun {α β : Type} [Fintype α] [Fintype β]
    (s : Finset α) (D : ℕ) (a : α →₀ ℕ) (b : β →₀ ℕ) =>
  Finsupp.equivFunOnFinite.symm (fun i : ReesVar α β =>
    Sum.elim (fun k => ite (k = (0:Fin 2)) D (Finsupp.degree a - ∑ j ∈ s, a j))
      (Sum.elim a b) (ofLex i)))

scoped notation "ReesStrip" => (fun {α β : Type} [Fintype α] [Fintype β]
    (d : ReesVar α β →₀ ℕ) =>
  Finsupp.equivFunOnFinite.symm fun i : α ⊕ β => d (toLex (Sum.inr i)))

theorem rees_word (s : Finset σ) (D : ℕ) (a : σ →₀ ℕ) (b : ι →₀ ℕ) :
    let d := ReesWord s D a b
    reesT d = D ∧ reesX s d = ∑ i ∈ s, a i ∧ reesX univ d = a.degree ∧
      reesU d = b.degree ∧ reesValid s d ∧ d.degree ≤ 2*a.degree + b.degree + D := by
  have h : ∑ i ∈ s, a i ≤ ∑ i, a i := sum_le_sum_of_subset (subset_univ s)
  dsimp only [reesValid,reesX,reesZ,reesT,reesU]
  rw [Finsupp.degree_eq_sum (ReesWord s D a b)]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (∑ i : Fin 2 ⊕ (σ ⊕ ι), (ReesWord s D a b) (toLex i)) ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [Finsupp.coe_equivFunOnFinite_symm,ofLex_toLex,Sum.elim_inl,Sum.elim_inr,
    ite_true,one_ne_zero,ite_false,Finsupp.degree_eq_sum]
  simp only [true_and, Nat.sub_add_cancel h]
  omega

theorem rees_eval_strip (g : ι → MvPolynomial σ ℂ) (d : Mono) (z : ℂ) :
    aeval (ReesSub g) (monomial d z) =
      aeval (Sum.elim X g) (monomial (ReesStrip d) z) := by
  rw [aeval_monomial,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  change (∏ i : Fin 2 ⊕ (σ ⊕ ι), ReesSub g (toLex i) ^ d (toLex i)) = _
  rw [Fintype.prod_sum_type]
  simp

theorem rees_eval_word (s : Finset σ) (D : ℕ) (g : ι → MvPolynomial σ ℂ)
    (a : σ →₀ ℕ) (b : ι →₀ ℕ) (z : ℂ) :
    aeval (ReesSub g) (monomial (ReesWord s D a b) z) =
      monomial a z * (∏ j, g j ^ b j) := by
  rw [rees_eval_strip,aeval_monomial,monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type]
  simp [mul_assoc]

end LocalPolynomialInterpolation
