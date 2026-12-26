import QuantumCommon.Core

/-! A uniform quadratic bound for the weak entries of a row or column. -/
noncomputable section
namespace QuantumCommon
open Matrix

def riskWeight {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℝ :=
  max (2 * ‖D i j‖) (1 / (32 * (d : ℝ)))

private theorem risk_weight_point (x t : ℝ) (ht : 0 < t) :
    max (2 * x) (1 / t) ≤ t * x^2 + 1 / t := by
  refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg ht.le (sq_nonneg _)))
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith only [sq_nonneg (t * x - 1)]

theorem risk_cap {d : ℕ} (f : Fin d → ℝ) (P : Fin d → Prop) [DecidablePred P]
    (hd : 0 < d)
    (h : ∀ j, P j → ∑ k ∈ Finset.Iic j, f k ^ 2 ≤ 4 / (4096 * (d : ℝ))) :
    (∑ j, if P j then max (2 * f j) (1 / (32 * (d : ℝ))) else 0) ≤ 1/16 := by
  let S := Finset.univ.filter P
  rw [← Finset.sum_filter]
  by_cases hs : S.Nonempty
  · have hm := h (S.max' hs) (Finset.mem_filter.mp (S.max'_mem hs)).2
    have hb : ∑ j ∈ S, f j ^ 2 ≤ 4 / (4096 * (d : ℝ)) := by
      refine le_trans ?_ hm
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_Iic.mpr (Finset.le_max' S j hj)) fun _ _ _ => sq_nonneg _
    have hc : (S.card : ℝ) ≤ d := by
      exact_mod_cast (show S.card ≤ d by simpa using Finset.card_le_univ S)
    have ht : 0 < 32 * (d : ℝ) := by positivity
    calc
      _ ≤ ∑ j ∈ S, (32 * (d : ℝ) * f j ^ 2 + 1 / (32 * (d : ℝ))) :=
        Finset.sum_le_sum fun j _ => risk_weight_point (f j) _ ht
      _ = 32 * (d : ℝ) * (∑ j ∈ S, f j ^ 2) + S.card * (1 / (32 * (d : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32 * (d : ℝ) * (4 / (4096 * (d : ℝ))) + (d : ℝ) * (1 / (32 * (d : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hb ht.le)
          (mul_le_mul_of_nonneg_right hc (by positivity))
      _ = _ := by field_simp; ring
  · change (∑ j ∈ S, max (2 * f j) (1 / (32 * (d : ℝ)))) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

end QuantumCommon

