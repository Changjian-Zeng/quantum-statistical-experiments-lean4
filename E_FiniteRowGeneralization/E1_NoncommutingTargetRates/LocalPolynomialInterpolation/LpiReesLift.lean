import LpiReesPack
import LpiReesShape

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

theorem rees_lift (s : Finset σ) (g : ι → MvPolynomial σ ℂ) (e n D N : ℕ)
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous n)
    (hx : ∀ a ∈ p.support, N ≤ ∑ i ∈ s, a i)
    (A : ℝ) (hA : 1 ≤ A) (w : ReesVar σ ι → ℕ) (m : ℕ)
    (hw : ∀ a, Finsupp.weight w a ≤ m * a.degree) :
    ∃ f : Poly, reesShape s e n D f ∧ aeval (ReesSub g) f = p ∧
      (∀ d ∈ f.support, reesT d = D ∧ N ≤ reesX s d) ∧
      Mass (fun a => A ^ Finsupp.weight w a) f ≤
        (A^(m*2))^(n+D+1) * Mass (Scale 1) p := by
  classical
  let b := (0 : ι →₀ ℕ)
  let d (a : σ →₀ ℕ) := ReesWord s D a b
  let f (a : σ →₀ ℕ) := monomial (d a) (p.coeff a)
  refine ⟨∑ a ∈ p.support, f a,?_,?_,?_,?_⟩
  · apply rees_shape_sum
    intro a ha x hx'
    rw [mem_singleton.mp (support_monomial_subset hx')]
    obtain ⟨ht,_,hv,hu,hv',_⟩ := rees_word s D a b
    refine ⟨hv',?_,?_⟩
    · unfold reesDegree
      rw [hv,hu,show b.degree = 0 by simp [b],mul_zero,add_zero]
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp ha)
    · unfold reesLevel
      rw [ht,hu,show b.degree = 0 by simp [b],add_zero]
  · rw [map_sum]
    refine Eq.trans ?_ p.as_sum.symm
    refine sum_congr rfl fun a _ => ?_
    rw [rees_eval_word s D g a b (p.coeff a)]
    simp [b]
  · intro x hx'
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp (MvPolynomial.support_sum hx')
    rw [mem_singleton.mp (support_monomial_subset hxa)]
    obtain ⟨ht,hs,_⟩ := rees_word s D a b
    exact ⟨ht,hs.symm ▸ hx a ha⟩
  apply (mass_sum (u := fun a => A ^ Finsupp.weight w a)
    (fun _ => pow_nonneg (zero_le_one.trans hA) _) _ f).trans
  dsimp only
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  unfold f
  apply (mass_single (fun t => A ^ Finsupp.weight w t) (d a) (p.coeff a)).le.trans
  rw [one_pow,mul_one,mul_comm _ ‖_‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← pow_mul,mul_assoc]
  apply pow_le_pow_right₀ hA
  refine (hw (d a)).trans (Nat.mul_le_mul_left _ ?_)
  have ht : (d a).degree ≤ 2*a.degree + b.degree + D := (rees_word s D a b).2.2.2.2.2
  have hn : a.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp ha)
  rw [hn,show b.degree = 0 by simp [b]] at ht
  omega

end LocalPolynomialInterpolation
