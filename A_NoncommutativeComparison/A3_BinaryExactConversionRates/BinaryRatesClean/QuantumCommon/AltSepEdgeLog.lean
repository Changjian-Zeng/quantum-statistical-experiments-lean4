import QuantumCommon.AltSepEdgeBound

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

/-- The sign change comes from the reciprocal of the original exponent. -/
theorem altEdgeGap_log_iff {c s : ℝ} (hc : 0 < c) (hs : s ≠ 0) :
    0 ≤ altEdgeGap c s ↔
      (s < 0 → Real.log ((1 + (3 : ℝ)^(-s))/2) ≤ (-s) * Real.log c) ∧
      (0 < s → (-s) * Real.log c ≤ Real.log ((1 + (3 : ℝ)^(-s))/2)) := by
  let m := (1 + (3 : ℝ)^(-s))/2
  have hm : 0 < m := by unfold m; positivity
  have hp := Real.rpow_pos_of_pos hc (-s)
  have hv : 0 < (1/4 : ℝ)^(-s) := by positivity
  have he : altEdgeGap c s = (s⁻¹ * (1/4 : ℝ)^(-s)) * (m - c^(-s)) := by
    rw [altEdgeGap_formula hc hs, show (3/4:ℝ) = 3 * (1/4) by norm_num,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1/4),
      Real.mul_rpow hc.le (by norm_num : (0:ℝ) ≤ 1/4)]
    unfold m
    ring
  change 0 ≤ altEdgeGap c s ↔ (s < 0 → Real.log m ≤ (-s) * Real.log c) ∧
    (0 < s → (-s) * Real.log c ≤ Real.log m)
  rw [he, ← Real.log_rpow hc, Real.log_le_log_iff hm hp, Real.log_le_log_iff hp hm]
  rcases lt_or_gt_of_ne hs with h | h
  · have hn := mul_neg_of_neg_of_pos (inv_lt_zero.mpr h) hv
    refine ⟨fun ha => ⟨fun _ => ?_,fun h' => (h.not_gt h').elim⟩,
      fun ha => mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr (ha.1 h))⟩
    exact le_of_not_gt fun ht => ha.not_gt (mul_neg_of_neg_of_pos hn (sub_pos.mpr ht))
  · have hn := mul_pos (inv_pos.mpr h) hv
    refine ⟨fun ha => ⟨fun h' => (h.not_gt h').elim,fun _ => ?_⟩,
      fun ha => mul_nonneg hn.le (sub_nonneg.mpr (ha.2 h))⟩
    exact le_of_not_gt fun ht => ha.not_gt (mul_neg_of_pos_of_neg hn (sub_neg.mpr ht))

/-- Non-strict scalar bounds suffice for feasibility of the identity matrix. -/
theorem altEdge_grid_of_gap {T : Finset ℚ} {c : ℝ} (hc : 0 < c)
    (h : ∀ q ∈ T, 0 ≤ altEdgeGap c q) :
    WinSDP altEdgeSource altEdgeTarget c T altEdgeChoi := by
  refine winSDP_iff.mpr ⟨altEdgeChannel,rfl,altEdge_anchor,fun q hq => ?_⟩
  by_cases hs : (q : ℝ) = 0
  · rw [WinReads, hs, _root_.inv_zero, zero_smul]
    exact PosSemidef.zero
  rw [WinReads, ← altPath_eq (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
    _ _ hc hs altEdgeChannel]
  exact (altEdge_path_psd hc altEdgeChannel).mpr (h q hq)

end QuantumCommon
