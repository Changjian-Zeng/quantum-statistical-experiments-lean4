import QuantumCommon.AdaptiveDefs

/-! Asymmetric scaling of a matrix on a selected set of entries. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {d : ℕ} (W : Fin d → Fin d → Prop) [DecidableRel W]
    (D : Matrix (Fin d) (Fin d) ℂ)

def adaptiveCol (j : Fin d) : ℝ :=
  ∑ i, if W i j then ‖D i j‖^2 else 0

def adaptiveLeft (_i j : Fin d) : ℝ :=
  1 / (16 * (d : ℝ)) + 2 * adaptiveCol W D j / (1/32)

def adaptiveRight (i j : Fin d) : ℝ :=
  1 / (16 * (d : ℝ)) + 2 * (1/32) * ‖D i j‖^2 / adaptiveCol W D j

private theorem adaptive_floor_sum (i : Fin d) :
    (∑ _ : Fin d, 1 / (16 * (d : ℝ))) = 1/16 := by
  have hd := Nat.zero_lt_of_lt i.isLt
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem adaptive_col_pos (j : Fin d) : 0 ≤ adaptiveCol W D j := by
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem adaptive_row_cap
    (h : (∑ i, ∑ j, if W i j then ‖D i j‖^2 else 0) ≤ (1/32 : ℝ)^2) (i : Fin d) :
    (∑ j, if W i j then adaptiveLeft W D i j else 0) ≤ 1/8 := by
  have ht : ∑ j, adaptiveCol W D j ≤ (1/32 : ℝ)^2 := by
    rw [Finset.sum_comm] at h
    exact h
  calc
    _ ≤ ∑ j, adaptiveLeft W D i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hn := adaptive_col_pos W D j
      split
      · exact le_rfl
      · unfold adaptiveLeft
        positivity
    _ = 1/16 + 2 * (∑ j, adaptiveCol W D j) / (1/32) := by
      unfold adaptiveLeft
      rw [Finset.sum_add_distrib, adaptive_floor_sum i, ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := by linarith only [ht]

private theorem adaptive_col_cap (j : Fin d) :
    (∑ i, if W i j then adaptiveRight W D i j else 0) ≤ 1/8 := by
  calc
    _ ≤ ∑ i, (1 / (16 * (d : ℝ)) + 2 * (1/32) *
        (if W i j then ‖D i j‖^2 else 0) / adaptiveCol W D j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hw : W i j
      · rw [ite_eq_left hw, ite_eq_left hw]
        exact le_rfl
      · rw [ite_eq_right hw, ite_eq_right hw, mul_zero, zero_div, add_zero]
        positivity
    _ = 1/16 + 2 * (1/32) * adaptiveCol W D j / adaptiveCol W D j := by
      rw [Finset.sum_add_distrib, adaptive_floor_sum j, ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      by_cases hz : adaptiveCol W D j = 0
      · rw [hz, div_zero]
        norm_num
      · rw [mul_div_cancel_right₀ _ hz]
        norm_num

private theorem adaptive_product (i j : Fin d) (hw : W i j) :
    4 * ‖D i j‖^2 ≤ adaptiveLeft W D i j * adaptiveRight W D i j := by
  have hc := adaptive_col_pos W D j
  have ht : ‖D i j‖^2 ≤ adaptiveCol W D j := by
    unfold adaptiveCol
    have hn (k : Fin d) (_ : k ∈ Finset.univ) :
        0 ≤ if W k j then ‖D k j‖^2 else 0 := by split <;> positivity
    simpa only [ite_eq_left hw] using Finset.single_le_sum hn (Finset.mem_univ i)
  unfold adaptiveLeft adaptiveRight
  rcases hc.eq_or_lt with h | h
  · rw [show ‖D i j‖^2 = 0 from le_antisymm (ht.trans h.ge) (sq_nonneg _), mul_zero]
    positivity
  calc
    _ = (2 * adaptiveCol W D j / (1/32)) *
        (2 * (1/32) * ‖D i j‖^2 / adaptiveCol W D j) := by field_simp; ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

theorem adaptive_balance (h : (∑ i, ∑ j, if W i j then ‖D i j‖^2 else 0) ≤ (1/32 : ℝ)^2) :
    (∀ i j, 1 / (16 * (d : ℝ)) ≤ adaptiveLeft W D i j) ∧
    (∀ i j, 1 / (16 * (d : ℝ)) ≤ adaptiveRight W D i j) ∧
    (∀ i, (∑ j, if W i j then adaptiveLeft W D i j else 0) ≤ 1/8) ∧
    (∀ j, (∑ i, if W i j then adaptiveRight W D i j else 0) ≤ 1/8) ∧
    (∀ i j, W i j → 4 * ‖D i j‖^2 ≤ adaptiveLeft W D i j * adaptiveRight W D i j) := by
  refine ⟨?_, ?_, adaptive_row_cap W D h, adaptive_col_cap W D, adaptive_product W D⟩
  · intro i j
    have hc := adaptive_col_pos W D j
    exact le_add_of_nonneg_right (by positivity)
  · intro i j
    have hc := adaptive_col_pos W D j
    exact le_add_of_nonneg_right (by positivity)

end QuantumCommon
