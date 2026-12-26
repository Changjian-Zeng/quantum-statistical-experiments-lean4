import QuantumCommon.GapPhase

/-! Rescaling a finite frequency estimate. -/
namespace QuantumCommon

theorem gap_threshold_sq {n k M : ℕ} {c d L e : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hM : 0 < M) (hm : (M:ℝ) ≤ L+2)
    (hn : (n:ℝ)*c*d^2*M < 64*(((32*(16*k):ℕ):ℝ)*((16*(M:ℝ)/e)*(1+d)))^2) :
    (n:ℝ)*e^2 ≤ (64*512^2*16^2*(1+d)^2/(c*d^2)) * (k:ℝ)^2 * (L+2) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  push_cast at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < c*d^2*M by positivity)
  calc
    _ = (n:ℝ)*c*d^2*M * e^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (sq_nonneg e)
    _ = _ := by field_simp; ring

end QuantumCommon
