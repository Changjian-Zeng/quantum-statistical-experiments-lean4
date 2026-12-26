import QuantumCommon.UnequalEffect
import QuantumCommon.TriangleResidual

/-! Changing the second diagonal coefficient leaves the specified pairings unchanged. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

theorem unequal_residual (x y a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s t : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    (hD : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1)
    (hf : ∑ i, vecProj (x i) = 1)
    (hr : (1 - ∑ i, ∑ j, if W i j then unequalEffect (a i) (b j) (s i j) (t i j) (D i j)
      else 0).PosSemidef) :
    ∃ w : Fin d → F → ℂ,
      (∀ i p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      1 - (∑ i, ∑ j, if W i j then unequalEffect (a i) (b j) (s i j) (t i j) (D i j)
        else 0) = ∑ i, vecProj (w i) := by
  refine triangle_frame x y W (fun i p j h => hd i j p j h le_rfl) hf hr ?_
  intro p q hpq
  have he := triangle_cancel x y a b W s D hd hx hy ha hb hD hpq
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum] at he ⊢
  refine Eq.trans (congrArg (fun z => star (x p) ⬝ᵥ ((1 : Matrix F F ℂ) *ᵥ y q) - z) ?_) he
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : W i j
  · have hz : star (x p) ⬝ᵥ (vecProj (b j) *ᵥ y q) = 0 := by
      have hu : vecProj (b j) *ᵥ y q = (star (b j) ⬝ᵥ y q) • b j := by
        rw [vecProj, Matrix.vecMulVec_mulVec]
        ext k
        exact mul_comm _ _
      rw [hu, dotProduct_smul, smul_eq_mul]
      rcases lt_or_ge q j with hj|hj
      · rw [Matrix.star_dotProduct (b j), hy q j hj, star_zero, zero_mul]
      · rw [hb p j (hd p j p q le_rfl hj hpq), mul_zero]
    simp only [ite_eq_left h, unequalEffect, pairEffect, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, hz, smul_zero]
  · rw [ite_eq_right h, ite_eq_right h]

end QuantumCommon
