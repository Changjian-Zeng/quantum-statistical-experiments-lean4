import QuantumCommon.ArcRank
import QuantumCommon.ArcThreshold

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


theorem arc_short {n d w D P s c : ℝ} {k : ℕ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) (hw : 0 < w) (hD : 1 ≤ D)
    (hwd : w ≤ D*(1+d)) (hP : 0 < P) (hk : 1 ≤ k) (hm : n/w^3 ≤ P) :
    bandConstant D s c P * min (√(n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) := by
  have hD' : 0 < D := by linarith
  have hh := (div_le_iff₀ (pow_pos hw 3)).mp hm
  have he := hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw.le hwd 3) hP.le)
  rw [mul_pow] at he
  calc
    _ ≤ 1/(P*D^3)*(n/(1+d)^3) := mul_le_mul (min_le_right _ _)
      (min_le_right _ _) (by positivity) (by positivity)
    _ ≤ 1 := by
      rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
      linarith
    _ ≤ _ := by exact_mod_cast hk

theorem arc_smaller {D s c P Q : ℝ} (hD : 1 ≤ D) (hP : 0 < P) (h : P ≤ Q) :
    bandConstant D s c Q ≤ bandConstant D s c P := by
  have hd : 0 < D := by linarith
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right h (by positivity)))

end QuantumCommon
