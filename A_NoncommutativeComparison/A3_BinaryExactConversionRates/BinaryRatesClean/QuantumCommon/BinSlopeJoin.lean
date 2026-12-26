import QuantumCommon.BinSlope
import QuantumCommon.BinCurve

/-! All slope estimates use the same dyadic table and the same scale. -/
namespace QuantumCommon

theorem binSlope_bounds (N : ℕ) (hN : 6 ≤ N) (t : ℝ) (ht : 0 < t) :
    BinBounds N (binH (fun k => binF N (2^k * t))) := by
  rw [binSlope_eq]
  have hp := binSlopeRaw_pos t ht
  have hl := binSlopeRaw_lower t ht
  have hu := binSlopeRaw_upper t ht
  exact ⟨binMean_pos N _ hp, binMean_lower N _ hl, binMean_upper N _ hu,
    binCurve_lower N hN _ hp hl hu, binMean_concave N _ hp (binSlopeRaw_concave t ht)⟩

/-- A table of size N+1 also works with error index M. -/
theorem binSlope_effective (N M : ℕ) (hM : 5 ≤ M) (he : 3 * (M+1) ≤ 4 * (N+5))
    (t : ℝ) (ht : 0 < t) :
    BinBounds M (binH (fun k => binF N (2^k * t))) := by
  rw [binSlope_eq]
  have hp := binSlopeRaw_pos t ht
  have hl := binSlopeRaw_lower t ht
  have hu := binSlopeRaw_upper t ht
  refine ⟨binMean_pos N _ hp, binMean_lower N _ hl, binMean_upper N _ hu,
    fun j => binCurve_lower_general N _ hp hl hu j ?_ ?_, binMean_concave N _ hp
      (binSlopeRaw_concave t ht)⟩
  · have hm : (5:ℝ) ≤ M := by exact_mod_cast hM
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [hm]
  · have h : 3 * ((M:ℝ)+1) ≤ 4 * ((N:ℝ)+5) := by exact_mod_cast he
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]

end QuantumCommon
