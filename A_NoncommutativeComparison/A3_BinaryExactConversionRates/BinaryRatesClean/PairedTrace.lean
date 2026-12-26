import PureInput

noncomputable section
namespace ExteriorPowers
open QCert Matrix
open scoped Kronecker

variable {D E : Type} [Fintype D] [Fintype E]

theorem paired_inner (x z : D → ℂ) (y w : E → ℂ) :
    star (paired x y) ⬝ᵥ paired z w = (star x ⬝ᵥ z) * (star y ⬝ᵥ w) := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.star_apply, paired, star_mul]
  ring

theorem paired_action (A : Sq D) (B : Sq E) (x : D → ℂ) (y : E → ℂ) :
    (A ⊗ₖ B) *ᵥ paired x y = paired (A *ᵥ x) (B *ᵥ y) := by
  funext p
  simp only [paired, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem paired_trace (A : Sq D) (B : Sq E) (x : D → ℂ) (y : E → ℂ) :
    star (paired x y) ⬝ᵥ ((A ⊗ₖ B) *ᵥ paired x y) =
      (star x ⬝ᵥ (A *ᵥ x)) * (star y ⬝ᵥ (B *ᵥ y)) := by
  rw [paired_action, paired_inner]

theorem paired_unit (x : D → ℂ) (y : E → ℂ) (u : star x ⬝ᵥ x = 1) (v : star y ⬝ᵥ y = 1) :
    star (paired x y) ⬝ᵥ paired x y = 1 := by
  rw [paired_inner, u, v, one_mul]

end ExteriorPowers

#print axioms ExteriorPowers.paired_inner
#print axioms ExteriorPowers.paired_action
#print axioms ExteriorPowers.paired_trace
#print axioms ExteriorPowers.paired_unit
