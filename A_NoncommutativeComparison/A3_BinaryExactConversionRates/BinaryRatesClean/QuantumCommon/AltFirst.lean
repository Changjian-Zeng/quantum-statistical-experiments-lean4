import QuantumCommon.AltAsymptotic

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open Set Filter Topology Real

/-- The first failing denominator, used on the half-open interval [1,2). -/
def altFirst (c : ℝ) := sInf {N : ℕ | 2 ≤ N ∧
  AltFails altEdgeSource altEdgeTarget c (winNetNat N)}

def altDelta (c : ℝ) := log 2 - log c

theorem altFirst_min {c : ℝ} (hc : 1 ≤ c) (hd : c < 2) :
    IsLeast {N : ℕ | 2 ≤ N ∧ AltFails altEdgeSource altEdgeTarget c (winNetNat N)}
      (altFirst c) := by
  have hn := (altFails_global (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
    altEdgeSource altEdgeTarget hc).mp (fun h => hd.not_ge ((altEdge_threshold c).mp h))
  exact ⟨Nat.sInf_mem hn,fun _ h => Nat.sInf_le h⟩

theorem altEdge_detect_iff {c : ℝ} (hc : 1 ≤ c) {N : ℕ} (hn : 2 ≤ N) :
    AltFails altEdgeSource altEdgeTarget c (winNetNat N) ↔ altEdgeLoss N < altDelta c := by
  obtain ⟨hl,_,h⟩ := altCut_spec altEdgePair_state altEdgeTarget_state
    altEdgeSource altEdgeTarget (winNetNat_good hn)
  rw [altFails_iff (altEdgePair_state 0).1 (altEdgeTarget_state 0).1,
    ← not_exists, (h c hc).2,not_le,altEdgeLoss,altEdge_opt,altDelta,
    sub_lt_sub_iff_left,log_lt_log_iff (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hl)]

theorem altDelta_limit : Tendsto altDelta (𝓝[<] (2:ℝ)) (𝓝 0) := by
  have hh := (continuousAt_const (y := log 2)).sub (continuousAt_log (by norm_num : (2:ℝ) ≠ 0))
  simpa only [Pi.sub_apply,sub_self] using! (hh.continuousWithinAt (s := Set.Iio (2:ℝ))).tendsto

theorem altFirst_diverges : Tendsto altFirst (𝓝[<] (2:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  have h := (tendsto_const_nhds (x := (B:ℝ))).mul altDelta_limit
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds altDefect_pos),
    Ico_mem_nhdsLT (by norm_num : (1:ℝ) < 2)] with c hsmall hc
  change (B:ℝ) * altDelta c < altDefect at hsmall
  have hd := altFirst_min hc.1 hc.2
  have he := (altEdge_detect_iff hc.1 hd.1.1).mp hd.1.2
  have hpos : 0 < (altFirst c : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd.1.1)
  have hlow := (div_lt_iff₀ hpos).mp ((altEdge_lower hd.1.1).trans_lt he)
  by_contra! hlt
  have hp : 0 ≤ altDelta c := sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le hc.1) hc.2.le)
  have hk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) hp
  linarith

/-- No monotonicity of consecutive meshes is required. Minimality supplies
    the preceding successful mesh. -/
theorem altFirst_limit :
    Tendsto (fun c => (altFirst c : ℝ) * altDelta c) (𝓝[<] (2:ℝ)) (𝓝 altEdgeConstant) := by
  have hl := altEdge_scaled.comp altFirst_diverges
  have hu := (altEdge_scaled.comp ((tendsto_sub_atTop_nat 1).comp altFirst_diverges)).add
    altDelta_limit
  rw [add_zero] at hu
  have he := Ico_mem_nhdsLT (by norm_num : (1:ℝ) < 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [he] with c hc
    have hd := altFirst_min hc.1 hc.2
    exact mul_le_mul_of_nonneg_left ((altEdge_detect_iff hc.1 hd.1.1).mp hd.1.2).le
      (Nat.cast_nonneg _)
  · filter_upwards [he,altFirst_diverges.eventually (eventually_ge_atTop 3)] with c hc hn
    change 3 ≤ altFirst c at hn
    have hd := altFirst_min hc.1 hc.2
    have hprev : altDelta c ≤ altEdgeLoss (altFirst c - 1) := by
      by_contra! h
      have he := hd.2 (show altFirst c - 1 ∈ {N : ℕ | 2 ≤ N ∧
          AltFails altEdgeSource altEdgeTarget c (winNetNat N)} from
        ⟨by omega,(altEdge_detect_iff hc.1 (by omega)).mpr h⟩)
      omega
    simp only [Function.comp_apply]
    calc
      _ = ((altFirst c - 1:ℕ):ℝ) * altDelta c + altDelta c := by
        rw [Nat.cast_sub (by omega : 1 ≤ altFirst c),Nat.cast_one]; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg _)) _

end QuantumCommon
