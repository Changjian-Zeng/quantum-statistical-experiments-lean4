import QuantumCommon.Core

/-! A feasible positive ratio at the continuous boundary. -/
namespace QuantumCommon

theorem spin_edge {c s : ℝ} {h m j : ℕ}
    (hc : 0 < c) (hs : 0 < s) (hm : 0 < m) (hh : m < h)
    (hg : c * Real.sqrt m ≤ s * Real.sqrt ((h : ℝ) - m))
    (hj : (j : ℝ) ≤ (s * Real.sqrt ((h : ℝ) - m) - c * Real.sqrt m)^2) :
    ∃ r : ℝ, 0 < r ∧ c*r ≤ s ∧ c*s*(((h : ℝ) - m)*r^2 + m) ≤
      ((h : ℝ)*s^2 - j - (s^2 - c^2)*m)*r := by
  let x := Real.sqrt (m : ℝ)
  let y := Real.sqrt ((h : ℝ) - m)
  have hd : 0 < (h : ℝ) - m := sub_pos.mpr (by exact_mod_cast hh)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := Real.sqrt_pos.mpr hd
  have hx' : x^2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hy' : y^2 = (h : ℝ) - m := Real.sq_sqrt hd.le
  have hr := div_pos hx hy
  refine ⟨x/y, hr, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hy).mpr hg
  change (j : ℝ) ≤ (s*y - c*x)^2 at hj
  have hmid : 2*c*s*x*y ≤ (h : ℝ)*s^2 - j - (s^2 - c^2)*m := by
    linarith only [hj, congrArg (fun t : ℝ => s^2*t) hy', congrArg (fun t : ℝ => c^2*t) hx']
  have hsq : ((h : ℝ) - m)*(x/y)^2 + m ≤ 2*x^2 := by
    rw [div_pow, hy', mul_div_cancel₀ _ hd.ne', hx']
    exact le_of_eq (by ring)
  calc
    _ ≤ c*s*(2*x^2) := mul_le_mul_of_nonneg_left hsq (mul_pos hc hs).le
    _ = 2*c*s*x*y*(x/y) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hmid hr.le

end QuantumCommon
