import LpiReesWitness
import LpiReesStrip
import LpiReesIdeal
import LpiReesReduce

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]

theorem rees_combined (g : ι → MvPolynomial σ ℂ) {e : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) (s : Finset σ) :
    ∃ (c : ℕ) (A : ℝ), 1 ≤ c ∧ 1 ≤ A ∧
    ∀ (n D K : ℕ) (p : MvPolynomial σ ℂ), p.IsHomogeneous n →
    p ∈ (Ideal.span (Set.range g))^D → (∀ a ∈ p.support, c*D ≤ (∑ i ∈ s, a i) + K) →
    ∃ F : MvPolynomial (σ ⊕ ι) ℂ, aeval (Sum.elim X g) F = p ∧
      (∀ a ∈ F.support, (∑ i : ι, a (.inr i)) = D ∧ (∑ i : σ, a (.inl i)) + e * D = n ∧
        D ≤ (∑ i ∈ s, a (.inl i)) + K) ∧
      Mass (Scale 1) F ≤ A^(n+D+1) * Mass (Scale 1) p := by
  obtain ⟨A,B,w,hA,hr⟩ := rees_reduce s g e
  obtain ⟨m,_,hw⟩ := degree_ceiling w
  refine ⟨B+1,A^(m*2),by omega,one_le_pow₀ hA,?_⟩
  intro n D K p hp hj hx
  obtain ⟨q,hq,ht,he⟩ := rees_witness s g hg p hp hj
  obtain ⟨f,hf,hf',hxf,hm⟩ := rees_lift s g e n D ((B+1)*D-K) p hp
    (fun a ha => Nat.sub_le_iff_le_add.mpr (hx a ha)) A hA w m hw
  obtain ⟨r,hr,he',ht',hm'⟩ := hr n D K q hq ht f hf (hf'.trans he.symm)
    (fun a ha => by
      obtain ⟨hD,hx'⟩ := hxf a ha
      rw [hD]
      rw [add_mul,one_mul] at hx'
      omega)
  obtain ⟨F,hF,hxF,hb⟩ := rees_strip s g r hr ht'
  exact ⟨F,hF.trans (he'.trans he),hxF,hb.trans (hm'.trans hm)⟩

theorem rees_intersection (g : ι → MvPolynomial σ ℂ) {e : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) (s : Set σ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n D : ℕ, ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n →
      p ∈ (Ideal.span (Set.range g))^D → p ∈ (Ideal.span (X '' s))^(c*D) →
      p ∈ (Ideal.span (Set.range g))^D * (Ideal.span (X '' s))^D := by
  classical
  obtain ⟨c,_,hc,_,h⟩ := rees_combined g hg s.toFinset
  refine ⟨c,hc,?_⟩
  intro n D p hp hj hx
  rw [← Set.coe_toFinset s] at hx ⊢
  obtain ⟨F,hF,hxF,_⟩ := h n D 0 p hp hj (fun a ha => rees_coordinates hx a ha)
  rw [← hF]
  exact rees_convert _ g D F (fun a ha => ⟨(hxF a ha).1,(hxF a ha).2.2⟩)

theorem rees_expansion (g : ι → MvPolynomial σ ℂ) {e : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n D : ℕ, ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n →
      p ∈ (Ideal.span (Set.range g))^D →
      ∃ F : MvPolynomial (σ ⊕ ι) ℂ, aeval (Sum.elim X g) F = p ∧
        (∀ a ∈ F.support, (∑ i : ι, a (.inr i)) = D ∧ (∑ i : σ, a (.inl i)) + e * D = n) ∧
        Mass (Scale 1) F ≤ A^(n+D+1) * Mass (Scale 1) p := by
  obtain ⟨c,A,_,hA,h⟩ := rees_combined g hg ∅
  refine ⟨A,hA,?_⟩
  intro n D p hp hj
  obtain ⟨F,hF,hxF,hb⟩ := h n D (c*D) p hp hj (fun _ _ => Nat.le_add_left _ _)
  exact ⟨F,hF,fun a ha => ⟨(hxF a ha).1,(hxF a ha).2.1⟩,hb⟩

end LocalPolynomialInterpolation
