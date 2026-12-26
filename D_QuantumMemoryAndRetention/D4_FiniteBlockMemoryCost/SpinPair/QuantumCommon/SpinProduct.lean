import QuantumCommon.Core
import Mathlib.Data.Nat.Choose.Basic

/-! Multiplying consecutive ratio estimates without dividing by individual terms. -/
namespace QuantumCommon

theorem spin_product (y r : ℕ → ℝ) {h m : ℕ} (hm : m ≤ h)
    (hr : ∀ i < m, 0 ≤ r i)
    (hy : ∀ i < m, r i * ((h : ℝ) - i) * y i ≤ ((i : ℝ) + 1) * y (i+1)) :
    (h.choose m : ℝ) * (∏ i ∈ Finset.range m, r i) * y 0 ≤ y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' := Nat.le_of_succ_le hm
    have hh := ih hm' (fun i hi => hr i (by omega)) (fun i hi => hy i (by omega))
    have hchoose := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq h m)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hm'] at hchoose
    have hmul : 0 ≤ r m * ((h : ℝ) - m) :=
      mul_nonneg (hr m (Nat.lt_succ_self _)) (sub_nonneg.mpr (by exact_mod_cast hm'))
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 1 by positivity)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh hmul).trans (hy m (Nat.lt_succ_self _)))
    rw [Finset.prod_range_succ]
    exact le_of_eq (by
      linear_combination ((∏ i ∈ Finset.range m, r i) * r m * y 0) * hchoose)

theorem spin_product_const (y : ℕ → ℝ) {r : ℝ} {h m : ℕ} (hm : m ≤ h)
    (hr : 0 ≤ r)
    (hy : ∀ i < m, r * ((h : ℝ) - i) * y i ≤ ((i : ℝ) + 1) * y (i+1)) :
    (h.choose m : ℝ) * r^m * y 0 ≤ y m := by
  simpa only [Finset.prod_const, Finset.card_range] using
    spin_product y (fun _ => r) hm (fun _ _ => hr) hy

end QuantumCommon
