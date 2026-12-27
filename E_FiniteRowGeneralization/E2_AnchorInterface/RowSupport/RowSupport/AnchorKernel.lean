import RowSupport.AnchorChannel

/-! A common two-input kernel producing three independent output coordinates. -/
noncomputable section
namespace QuantumCommon
open Matrix

def anchorWord (i : Fin 3) (v : Fin 3 → Fin 3) : ℝ :=
  ∏ j, anchorTarget i (v j)

theorem anchor_word_sum (i : Fin 3) : ∑ v, anchorWord i v = 1 := by
  have e : ∑ j, anchorTarget i j = 1 := by
    fin_cases i <;> norm_num [anchorTarget, Fin.sum_univ_three]
  unfold anchorWord
  rw [← Fintype.prod_sum (κ := fun _ : Fin 3 => Fin 3) (fun _ j => anchorTarget i j)]
  simp [e]

theorem anchor_word_nonneg (i : Fin 3) (v : Fin 3 → Fin 3) : 0 ≤ anchorWord i v := by
  have h (k : Fin 3) : 0 ≤ anchorTarget i k := by
    fin_cases i <;> fin_cases k <;> norm_num [anchorTarget]
  exact Finset.prod_nonneg fun j _ => h (v j)

def anchorReport (i k : Fin 3) (v : Fin 3 → Fin 3) : ℝ :=
  (9 * anchorWord i v - anchorWord k v) / 4 - anchorWord 0 v

theorem anchor_report_sum (i k : Fin 3) : ∑ v, anchorReport i k v = 1 := by
  simp only [anchorReport, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    anchor_word_sum]
  norm_num

theorem anchor_report_nonneg (i k : Fin 3) (hi : i ≠ 0) (hk : k ≠ 0)
    (v : Fin 3 → Fin 3) : 0 ≤ anchorReport i k v := by
  by_cases h : ∀ j, v j = 0
  · have e (l : Fin 3) (hl : l ≠ 0) : anchorWord l v = (4/5)^3 := by
      fin_cases l <;> first | exact (hl rfl).elim | norm_num [anchorWord, anchorTarget, h]
    have g : anchorWord 0 v = 1 := by norm_num [anchorWord, h, anchorTarget]
    rw [anchorReport, g, e i hi, e k hk]
    norm_num
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have g : anchorWord 0 v = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have hz (l : Fin 3) (hl : l ≠ 0) : anchorTarget 0 l = 0 := by
        fin_cases l <;> first | exact (hl rfl).elim | norm_num [anchorTarget]
      exact hz _ hj
    have hcomp (l : Fin 3) : 0 ≤ anchorTarget k l ∧ anchorTarget k l ≤ 2 * anchorTarget i l := by
      fin_cases i <;> fin_cases k <;> fin_cases l <;>
        first | exact (hi rfl).elim | exact (hk rfl).elim | norm_num [anchorTarget]
    have e : anchorWord k v ≤ 8 * anchorWord i v := by
      calc
        _ ≤ ∏ j : Fin 3, 2 * anchorTarget i (v j) := by
          rw [anchorWord, Fin.prod_univ_three, Fin.prod_univ_three]
          have hh (j : Fin 3) := hcomp (v j)
          exact mul_le_mul
            (mul_le_mul (hh 0).2 (hh 1).2 (hh 1).1 ((hh 0).1.trans (hh 0).2))
            (hh 2).2 (hh 2).1
            (mul_nonneg ((hh 0).1.trans (hh 0).2) ((hh 1).1.trans (hh 1).2))
        _ = _ := by norm_num [Finset.prod_mul_distrib, anchorWord]
    rw [anchorReport, g]
    linarith only [e, anchor_word_nonneg i v]

def anchorKernel (u : Fin 2 → Fin 3) (v : Fin 3 → Fin 3) : ℝ :=
  if u 0 = 2 ∧ u 1 = 0 ∨ u 0 = 0 ∧ u 1 = 2 then anchorReport 1 2 v
  else if u 0 = 2 ∧ u 1 = 1 ∨ u 0 = 1 ∧ u 1 = 2 then anchorReport 2 1 v
  else anchorWord 0 v

theorem anchor_kernel_nonneg (u : Fin 2 → Fin 3) (v : Fin 3 → Fin 3) :
    0 ≤ anchorKernel u v := by
  unfold anchorKernel
  split
  · exact anchor_report_nonneg _ _ (by decide) (by decide) _
  split
  · exact anchor_report_nonneg _ _ (by decide) (by decide) _
  · exact anchor_word_nonneg _ _

theorem anchor_kernel_sum (u : Fin 2 → Fin 3) : ∑ v, anchorKernel u v = 1 := by
  by_cases h : u 0 = 2 ∧ u 1 = 0 ∨ u 0 = 0 ∧ u 1 = 2
  · simp only [anchorKernel, ite_eq_left h, anchor_report_sum]
  by_cases g : u 0 = 2 ∧ u 1 = 1 ∨ u 0 = 1 ∧ u 1 = 2
  · simp only [anchorKernel, ite_eq_right h, ite_eq_left g, anchor_report_sum]
  · simp only [anchorKernel, ite_eq_right h, ite_eq_right g, anchor_word_sum]

theorem anchor_kernel_map (i : Fin 3) (v : Fin 3 → Fin 3) :
    ∑ u, (∏ j, anchorSource i (u j)) * anchorKernel u v = ∏ j, anchorTarget i (v j) := by
  have e (f : (Fin 2 → Fin 3) → ℝ) :
      ∑ u, f u = ∑ a : Fin 3, ∑ b : Fin 3, f ![a,b] := by
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm f, Fintype.sum_prod_type]
    rfl
  change _ = anchorWord i v
  rw [e]
  fin_cases i <;> norm_num [Fin.sum_univ_three, Fin.prod_univ_two, anchorKernel,
    anchorSource, anchorReport] <;> ring

theorem anchor_kernel_block : plainBlocks anchorInput anchorGoal 2 3 :=
  anchor_channel anchorKernel anchor_kernel_nonneg anchor_kernel_sum anchor_kernel_map

end QuantumCommon
