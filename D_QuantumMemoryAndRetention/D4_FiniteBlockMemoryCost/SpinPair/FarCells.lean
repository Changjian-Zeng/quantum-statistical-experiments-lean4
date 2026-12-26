import CellColumns

noncomputable section
namespace FarCells
open Finset Module InnerProductSpace GroupSampling
open scoped InnerProductSpace

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype J] {a : I → E} {b : J → E} {R X : I → J → ℂ} {r t : ℝ}

theorem row_bound [DecidableEq I] (ha : ∀ i, ‖a i‖ = 1)
    (row : ∀ i, ∑ j, ‖R i j‖ ≤ r) : SideBound (first a R) r := by
  intro x
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [first,solo_norm ha,alpha_sq,← mul_sum]
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)

theorem col_bound [DecidableEq J] (hb : ∀ j, ‖b j‖ = 1)
    (col : ∀ j, ∑ i, ‖R i j‖ ≤ t) : SideBound (second b R) t := by
  intro y
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [second,solo_norm hb,beta_sq,← mul_sum]
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left (col j) (sq_nonneg _)

theorem far_cells [FiniteDimensional ℂ E]
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1)
    (cross : ∀ i j, X i j = R i j * ⟪a i,b j⟫_ℂ)
    (row : ∀ i, ∑ j, ‖R i j‖ ≤ r) (col : ∀ j, ∑ i, ‖R i j‖ ≤ t) :
    ∃ (A : I × J → I → E) (B : I × J → J → E),
      (∀ d i, i ≠ d.1 → A d i = 0) ∧ (∀ d j, j ≠ d.2 → B d j = 0) ∧
      (∀ d : I × J, R d.1 d.2 = 0 → A d = 0 ∧ B d = 0) ∧
      (∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = X i j) ∧
      (∀ d, imageWidth (A d) (B d) ≤ 2) ∧ SideBound A r ∧ SideBound B t ∧
      (∀ i, ∑ d, rankOne ℂ (A d i) (A d i) =
        ((∑ j, ‖R i j‖ : ℝ):ℂ) • rankOne ℂ (a i) (a i)) ∧
      (∀ j, ∑ d, rankOne ℂ (B d j) (B d j) =
        ((∑ i, ‖R i j‖ : ℝ):ℂ) • rankOne ℂ (b j) (b j)) := by
  classical
  refine ⟨first a R,second b R,(fun d => solo_else _ _ _),(fun d => solo_else _ _ _),?_,
    (fun i j => (cell_cross a b R i j).trans (cross i j).symm),cell_width a b R,
    row_bound ha row,col_bound hb col,row_operator a R,col_operator b R⟩
  intro d h
  constructor <;> funext i <;> simp [first,second,solo,h,coefficient_zero.1,coefficient_zero.2]

end FarCells
