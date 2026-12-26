import QuantumCommon.AltOpt
import QuantumCommon.AltChord
import QuantumCommon.AltSepEdgeLog

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Real
variable {T : Finset ℚ} {a : ℝ}

theorem altEdge_cut (hT : ∀ q ∈ T, WinLabel q) (ha : 0 < a)
    (hu : ∀ q ∈ T, -(q:ℝ) ≤ a) (he : ∃ q ∈ T, -(q:ℝ) = a) :
    log (altCut altEdgeSource altEdgeTarget T) = altChord a / a := by
  obtain ⟨hl,C,hC⟩ := altCut_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget hT
  have hc := zero_lt_one.trans_le hl
  apply le_antisymm
  · have hm := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) ha.le
    rw [Real.rpow_zero] at hm
    have hlog : 0 ≤ altChord a := log_nonneg (by linarith)
    have h₁ := Real.one_le_exp_iff.mpr (div_nonneg hlog ha.le)
    rw [← Real.log_exp (altChord a / a)]
    apply Real.log_le_log hc
    apply (hC _ h₁).2.mp
    refine ⟨_,altEdge_grid_of_gap (Real.exp_pos _) (fun q hq => ?_)⟩
    rw [altEdgeGap_log_iff (Real.exp_pos _) (hT q hq).2.2,Real.log_exp]
    exact ⟨fun h => altChord_above ha (neg_pos.mpr h) (hu q hq),
      fun h => altChord_below ha (neg_lt_zero.mpr h)⟩
  · obtain ⟨q,hq,eq⟩ := he
    obtain ⟨Ψ,_,_,h⟩ := winSDP_iff.mp ((hC _ hl).1.mpr le_rfl)
    have hh := h q hq
    have hq' : (q:ℝ) < 0 := neg_pos.mp (eq.symm ▸ ha)
    rw [WinReads,← altPath_eq (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
      _ _ hc hq'.ne Ψ,altEdge_path_psd hc Ψ,altEdgeGap_log_iff hc hq'.ne] at hh
    have hp := hh.1 hq'
    rw [eq,mul_comm] at hp
    exact (div_le_iff₀ ha).mpr hp

theorem altEdge_opt : altOpt altEdgeSource altEdgeTarget = 2 := by
  obtain ⟨hp,_,h⟩ := altOpt_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget
  exact le_antisymm ((h 2 (by norm_num)).mp ((altEdge_threshold 2).mpr le_rfl))
    ((altEdge_threshold _).mp ((h _ hp).mpr le_rfl))

theorem altEdge_formula {N : ℕ} (hn : 2 ≤ N) :
    log (altCut altEdgeSource altEdgeTarget (winNetNat N)) =
      altChord (1 - 1/(N:ℝ)) / (1 - 1/(N:ℝ)) := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hd : 0 < (N:ℝ) := by linarith
  have hl : 0 < 1 - 1/(N:ℝ) := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  apply altEdge_cut (winNetNat_good hn) hl
  · intro q hq
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      push_cast
      exact (neg_nonpos.mpr (by positivity)).trans hl.le
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      push_cast
      rw [neg_neg,le_sub_iff_add_le,← add_div,div_le_one hd]
      exact hj'
  · refine ⟨-(((N-1:ℕ):ℚ)/N),Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨N-1,Finset.mem_Ico.mpr (by omega),rfl⟩)),?_⟩
    push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
    rw [neg_neg,sub_div,div_self hd.ne']

theorem altEdge_lower {N : ℕ} (hn : 2 ≤ N) :
    altDefect / N ≤ log (altOpt altEdgeSource altEdgeTarget) -
      log (altCut altEdgeSource altEdgeTarget (winNetNat N)) := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hd : 0 < (N:ℝ) := by linarith
  rw [altEdge_opt,altEdge_formula hn]
  have ha : 1/2 ≤ 1 - 1/(N:ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) h]
  have hu : 1 - 1/(N:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  exact le_trans (le_of_eq (by ring)) (altChord_bound ha hu)

end QuantumCommon
