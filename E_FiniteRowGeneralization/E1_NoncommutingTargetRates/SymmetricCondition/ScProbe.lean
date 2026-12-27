import ScAction
import ScNorm

namespace SymmetricCondition
open Finset MvPolynomial Matrix WithLp
open scoped Matrix.Norms.L2Operator
variable {I H : Type} [Fintype I] {n : ℕ}
local notation "Poly" => MvPolynomial (I × I) ℂ

omit [Fintype I] in
theorem mass_variable (D : ℝ) (i : I × I) :
    Mass (Scale D) (X i : Poly) = D := by
  change Mass (Scale D) (monomial (Finsupp.single i 1) (1 : ℂ)) = D
  rw [mass_single]
  simp

theorem mass_test (a : (Fin n → I) → ℂ) (c : Fin n → I)
    {D b : ℝ} (hD : 0 ≤ D) (ha : ∀ x, ‖a x‖ ≤ b) :
    Mass (Scale D) (TestPoly a c) ≤ (Fintype.card I : ℝ)^n * (b * D^n) := by
  dsimp only
  refine (mass_sum (scale_nn hD) _ _).trans ?_
  calc
    _ ≤ ∑ _x : Fin n → I, b * D^n := by
      refine sum_le_sum fun x _ => ?_
      refine (mass_product (scale_nn hD) (scale_mul D) _ _).trans ?_
      rw [mass_const]
      have hp : Mass (Scale D) (∏ l, (X (x l,c l) : Poly)) ≤ D^n := by
        refine (mass_prod hD _ _).trans ?_
        simp only [mass_variable,prod_const,card_univ,Fintype.card_fin,le_refl]
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (ha x) (pow_nonneg hD _))
    _ = _ := by simp

variable [Fintype H] [DecidableEq I]

omit [DecidableEq I] in
theorem dual_action (K : Matrix H (Fin n → I) ℂ) (y : H → ℂ)
    (M : Matrix (Fin n → I) (Fin n → I) ℂ) (c : Fin n → I) :
    (∑ x, (∑ r, star (y r) * K r x) * M x c) = ∑ r, star (y r) * (K*M) r c := by
  simp only [Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem restricted_mass (P : Matrix I I ℂ) (K : Matrix H (Fin n → I) ℂ) (y : H → ℂ)
    (hy : ‖toLp 2 y‖ ≤ 1) (c : Fin n → I) {D b : ℝ} (hD : 0 ≤ D)
    (hK : ‖K * Tens n P‖ ≤ b) :
    Mass (Scale D) (LeftAct P (TestPoly (fun x => ∑ r, star (y r) * K r x) c)) ≤
      (Fintype.card I : ℝ)^n * (b * D^n) := by
  rw [act_test]
  refine mass_test _ _ hD fun x => ?_
  rw [dual_action]
  exact (dual_column_le _ y hy x).trans hK

end SymmetricCondition
