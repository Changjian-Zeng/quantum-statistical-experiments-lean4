import LpiGlueStep

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_homogeneous_family [Fintype σ] [Fintype ι] (s : Finset T)
    (F : T → ι → Poly) (hf : ∀ i j, (F i j).IsHomogeneous 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n l : ℕ) (p : T → Poly) (M : ℝ), 0 ≤ M →
        (∀ i ∈ s, (p i).IsHomogeneous n) → (∀ i ∈ s, Mass (Scale 1) (p i) ≤ M) →
        (∀ i ∈ s, ∀ j ∈ s, p i - p j ∈
          (Ideal.span (Set.range (F i)) ⊔ Ideal.span (Set.range (F j)))^(K*l)) →
        ∃ q : Poly, q.IsHomogeneous n ∧ Mass (Scale 1) q ≤ C^(n+l+1)*M ∧
          ∀ i ∈ s, q - p i ∈ (Ideal.span (Set.range (F i)))^l :=
  glue_induct _ (glue_step F hf) s

theorem glue_homogeneous [Fintype σ] (s : Finset T)
    (F : T → σ → Poly) (hf : ∀ i j, (F i j).IsHomogeneous 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n l : ℕ) (p : T → Poly) (M : ℝ), 0 ≤ M →
        (∀ i ∈ s, (p i).IsHomogeneous n) → (∀ i ∈ s, Mass (Scale 1) (p i) ≤ M) →
        (∀ i ∈ s, ∀ j ∈ s, p i - p j ∈
          (Ideal.span (Set.range (F i)) ⊔ Ideal.span (Set.range (F j)))^(K*l)) →
        ∃ q : Poly, q.IsHomogeneous n ∧ Mass (Scale 1) q ≤ C^(n+l+1)*M ∧
          ∀ i ∈ s, q - p i ∈ (Ideal.span (Set.range (F i)))^l :=
  glue_homogeneous_family s F hf

theorem glue_uniform [Fintype σ] [Fintype ι] (t : Finset T)
    (F : T → ι → Poly) (hf : ∀ i j, (F i j).IsHomogeneous 1) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (s : Finset T), s ⊆ t → ∀ (n l : ℕ) (p : T → Poly) (M : ℝ), 0 ≤ M →
        (∀ i ∈ s, (p i).IsHomogeneous n) → (∀ i ∈ s, Mass (Scale 1) (p i) ≤ M) →
        (∀ i ∈ s, ∀ j ∈ s, p i - p j ∈
          (Ideal.span (Set.range (F i)) ⊔ Ideal.span (Set.range (F j)))^(K*l)) →
        ∃ q : Poly, q.IsHomogeneous n ∧ Mass (Scale 1) q ≤ C^(n+l+1)*M ∧
          ∀ i ∈ s, q - p i ∈ (Ideal.span (Set.range (F i)))^l := by
  classical
  choose k hk h using fun s => glue_homogeneous_family s F hf
  choose c hc hc' using h
  obtain ⟨B,hB⟩ := (t.powerset.finite_toSet.image c).bddAbove
  let K := max 2 (t.powerset.sup k)
  let A := max 1 B
  refine ⟨K,le_max_left _ _,A,le_max_left _ _,?_⟩
  intro s hs n l p M hM hp hm hh
  have he := mem_powerset.mpr hs
  have hK : k s ≤ K := (le_sup he).trans (le_max_right _ _)
  have hA : c s ≤ A := (hB (Set.mem_image_of_mem c he)).trans (le_max_right _ _)
  obtain ⟨q,hq,hq',hq''⟩ := hc' s n l p M hM hp hm (fun i hi j hj =>
    Ideal.pow_le_pow_right (Nat.mul_le_mul_right l hK) (hh i hi j hj))
  exact ⟨q,hq,hq'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (hc s)) hA _) hM),hq''⟩

end LocalPolynomialInterpolation
