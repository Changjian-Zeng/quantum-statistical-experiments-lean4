import QuantumCommon.SpinRootOrder
import QuantumCommon.SpinProduct
import QuantumCommon.SpinEdge

/-! Coefficient estimates from the full sequence of right roots. -/
namespace QuantumCommon

variable {c s r : ℝ} {h j m : ℕ}

theorem spin_root_gain (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hj : j ≤ h) (hh : m < h) (hg : c^2*m ≤ s^2*((h : ℝ) - m))
    (hr : 0 < r) (hw : c*r ≤ s) (he : spinBarrier c s h j m r) :
    (h.choose m : ℝ) * r^m * spinCoeff c s h j 0 ≤
      (h.choose m : ℝ) * (∏ i ∈ Finset.range m, spinRoot c s h j i) * spinCoeff c s h j 0 ∧
    (h.choose m : ℝ) * (∏ i ∈ Finset.range m, spinRoot c s h j i) * spinCoeff c s h j 0 ≤
      spinCoeff c s h j m := by
  obtain ⟨hm,hd⟩ := spin_roots hc hs hh hg hr hw he
  have hp (i : ℕ) (hi : i < m) : 0 < spinRoot c s h j i :=
    hr.trans_le (hm i hi.le).1
  have hf := spin_growth hc hs hu hj hh.le (spinRoot c s h j) hp
    (fun i hi => hd i (i+1) (Nat.le_succ _) hi.le) (fun i hi => (hm i hi.le).2.2)
  refine ⟨?_, spin_product _ _ hh.le (fun i hi => (hp i hi).le)
    (fun i hi => (hf i hi.le).2 hi)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (spin_root_product hc hs hh hg hr hw he) (Nat.cast_nonneg _)) (hf 0 (Nat.zero_le _)).1.le

theorem spin_root_corner (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hj : j ≤ h) (hm : 0 < m) (hh : m < h)
    (hg : c * Real.sqrt m ≤ s * Real.sqrt ((h : ℝ) - m))
    (hb : (j : ℝ) ≤ (s * Real.sqrt ((h : ℝ) - m) - c * Real.sqrt m)^2) :
    (h.choose m : ℝ) * (∏ i ∈ Finset.range m, spinRoot c s h j i) * spinCoeff c s h j 0 ≤
      spinCoeff c s h j m := by
  obtain ⟨r,hr,hw,he⟩ := spin_edge hc hs hm hh hg hb
  have hd : 0 < (h : ℝ) - m := sub_pos.mpr (by exact_mod_cast hh)
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) hg 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hd.le] at hsq
  exact (spin_root_gain hc hs hu hj hh hsq hr hw he).2

end QuantumCommon
