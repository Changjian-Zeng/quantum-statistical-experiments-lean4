import LpiGlueCoord
import LpiReesMain

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_intersect {τ : Type}
    [Fintype σ] [Fintype ι]
    (g : ι → Poly) (e : ℕ) (hg : ∀ i, (g i).IsHomogeneous e)
    (F : τ → Poly) (hf : ∀ i, (F i).IsHomogeneous 1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (n D : ℕ) (p : Poly), p.IsHomogeneous n →
      p ∈ (Ideal.span (Set.range g))^D → p ∈ (Ideal.span (Set.range F))^(c*D) →
      p ∈ (Ideal.span (Set.range g) * Ideal.span (Set.range F))^D := by
  obtain ⟨φ,ψ,hi,hh,hf',hf''⟩ := glue_coordinates F hf
  obtain ⟨c,hc,h⟩ := rees_intersection (φ ∘ g) (fun i => hh _ _ (hg i)) (Set.range Sum.inl)
  refine ⟨c,hc,?_⟩
  intro n D p he hj hk
  have ha := Ideal.mem_map_of_mem φ hj
  rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp] at ha
  have hb := Ideal.mem_map_of_mem φ hk
  rw [Ideal.map_pow] at hb
  have hm := Ideal.mem_map_of_mem ψ (h n D _ (hh n p he) ha (glue_pow_mono hf' _ hb))
  rw [hi,Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,Ideal.map_span,← Set.range_comp] at hm
  have hx : (ψ ∘ φ ∘ g) = g := by funext i; exact hi _
  rw [hx] at hm
  rw [mul_pow]
  exact Ideal.mul_mono le_rfl (glue_pow_mono hf'' _) hm

theorem glue_cross {τ : Type} (g : ι → Poly) (F : τ → Poly) :
    Ideal.span (Set.range g) * Ideal.span (Set.range F) =
      Ideal.span (Set.range (fun z : ι × τ => g z.1 * F z.2)) := by
  rw [Ideal.span_mul_span]
  congr 1
  apply Set.ext
  intro x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  rintro ⟨⟨i,j⟩,rfl⟩
  exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem glue_joint {τ : Type} (g : ι → Poly) (F : τ → Poly) :
    Ideal.span (Set.range (Sum.elim g F)) =
      Ideal.span (Set.range g) ⊔ Ideal.span (Set.range F) := by
  rw [← Ideal.span_union]
  congr 1
  apply Set.ext
  intro x
  constructor
  · rintro ⟨(i|j),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr j,rfl⟩

end LocalPolynomialInterpolation
