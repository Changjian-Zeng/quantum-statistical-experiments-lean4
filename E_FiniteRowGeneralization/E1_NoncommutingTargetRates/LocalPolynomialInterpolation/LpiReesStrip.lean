import LpiReesPack

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

theorem rees_strip (s : Finset σ) (g : ι → MvPolynomial σ ℂ) {e n D K : ℕ} (f : Poly)
    (h : reesShape s e n D f) (ht : ∀ a ∈ f.support, reesT a = 0 ∧ D ≤ reesX s a + K) :
    ∃ F : MvPolynomial (σ ⊕ ι) ℂ, aeval (Sum.elim X g) F = aeval (ReesSub g) f ∧
      (∀ a ∈ F.support, (∑ i : ι, a (.inr i)) = D ∧ (∑ i : σ, a (.inl i)) + e * D = n ∧
        D ≤ (∑ i ∈ s, a (.inl i)) + K) ∧ Mass (Scale 1) F ≤ Mass (Scale 1) f := by
  classical
  let p (a : Mono) := monomial (ReesStrip a) (f.coeff a)
  refine ⟨∑ a ∈ f.support, p a,?_,?_,?_⟩
  · conv_rhs => rw [f.as_sum]
    rw [map_sum,map_sum]
    exact sum_congr rfl fun a _ => (rees_eval_strip g a _).symm
  · intro a ha
    obtain ⟨d,hd,hda⟩ := mem_biUnion.mp (MvPolynomial.support_sum ha)
    rw [mem_singleton.mp (support_monomial_subset hda)]
    obtain ⟨_,hn,hD⟩ := h d hd
    obtain ⟨ht,hx⟩ := ht d hd
    unfold reesLevel at hD
    rw [ht,zero_add] at hD
    unfold reesDegree at hn
    rw [hD] at hn
    exact ⟨hD,hn,hx⟩
  apply (mass_sum (scale_nn (by norm_num : (0:ℝ) ≤ 1)) f.support p).trans
  refine sum_le_sum fun d _ => ?_
  unfold p
  rw [mass_single]
  simp

end LocalPolynomialInterpolation
