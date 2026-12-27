import LpiGlueExpansion
import LpiGlueSplit
import LpiGlueInduct

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_step [Fintype σ] [Fintype ι] (F : T → ι → Poly) (hf : ∀ i j, (F i j).IsHomogeneous 1)
    (s : Finset T) (j : T) :
    GlueStep (fun i => Ideal.span (Set.range (F i))) s j := by
  let I := fun i => Ideal.span (Set.range (F i))
  let G := fun i => Sum.elim (F i) (F j)
  have hG (i : T) (k : ι ⊕ ι) : (G i k).IsHomogeneous 1 := by
    cases k
    · exact hf _ _
    exact hf _ _
  have hG' (i : T) (k : ι ⊕ ι) : G i k ∈ I i ∨ G i k ∈ I j := by
    cases k with
    | inl u => exact Or.inl (Ideal.subset_span (Set.mem_range_self u))
    | inr u => exact Or.inr (Ideal.subset_span (Set.mem_range_self u))
  obtain ⟨ι,inst,g,hg,ht,_,c,hc,A,hA,ha⟩ := glue_expansion I (I j) G hG hG' s
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => Mass (Scale 1) (g i)).bddAbove
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hm (i : ι) : Mass (Scale 1) (g i) ≤ B :=
    (hb (Set.mem_range_self i)).trans (le_max_right _ _)
  refine ⟨c*2,Nat.mul_pos hc (by norm_num),(B*A)^2,
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB hA),?_⟩
  intro n l p he hp
  obtain ⟨Q,hq,hdeg,hb'⟩ := ha n (2*l) p he (fun i hi => by
    unfold G
    rw [glue_joint,← mul_assoc]
    exact hp i hi)
  obtain ⟨r,hr,hc',hi,hj⟩ := glue_split I (I j) s g hg ht hB hm Q hdeg
  rw [hq] at hj
  refine ⟨r,hr,?_,hi,hj⟩
  apply hc'.trans
  apply (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ B^(2*l))).trans
  rw [← mul_assoc,← pow_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg (scale_nn (by norm_num)) _)
  exact mul_le_mul (pow_le_pow_right₀ hB (by omega)) (pow_le_pow_right₀ hA (by omega))
    (by positivity) (by positivity)

end LocalPolynomialInterpolation
