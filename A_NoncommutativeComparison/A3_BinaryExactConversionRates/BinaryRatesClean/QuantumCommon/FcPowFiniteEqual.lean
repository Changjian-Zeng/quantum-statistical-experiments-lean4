import QuantumCommon.FcPowFiniteLimit

/-! Exact thresholds for indistinguishable inputs and arbitrary singular targets. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

open Filter Topology
variable {n m : ℕ}

omit [DecidableEq G] in
theorem fcBlock_traces (Y : Fin 2 → Sq G) (m : ℕ) :
    commonTraces (fcBlock Y m 0) (fcBlock Y m 1) =
      commonTraces (tpow (Y 0) m) (tpow (Y 1) m) := by
  unfold fcBlock
  rw [← tpow_word,← tpow_word,common_trace_reindex]

theorem fcBlock_mass_pos (hy : ∀ i, IsQuantumState (Y i))
    (hs : SharedRange (Y 0) (Y 1)) (m : ℕ) :
    0 < maximalMass (Y 0) (Y 1) m := by
  obtain ⟨c,hc,hm⟩ := (positive_common_iff (hy 0).1 (hy 1).1).mpr hs
  exact (pow_pos hc m).trans_le (le_csSup ⟨_,subtrace_le⟩ (common_trace_tpow hm m))

/-- The input length drops out when the two input rows coincide. -/
theorem fcCost_equal_input (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (he : X 0 = X 1)
    (hs : SharedRange (Y 0) (Y 1)) (n m : ℕ) :
    fcCost (fcBlock X n) (fcBlock Y m) ∅ = -log (maximalMass (Y 0) (Y 1) m) := by
  have hE : fcBlock X n 0 = fcBlock X n 1 := by unfold fcBlock; rw [he]
  have hp := fcBlock_mass_pos hy hs m
  have hg : IsGreatest (commonTraces (fcBlock Y m 0) (fcBlock Y m 1))
      (maximalMass (Y 0) (Y 1) m) := by
    rw [fcBlock_traces]
    exact common_trace_max (tpow_psd (hy 0).1 m) (tpow_psd (hy 1).1 m)
  have h := fcAt_empty_from_common (fcBlock_state hx n) (fcBlock_state hy m) hp hg.1
  have hl := fcLeast ⟨_,h⟩
  apply le_antisymm (hl.2 h)
  have hm := hg.2 ((fcAt_empty_iff_of_equal (fcBlock_state hx n) (fcBlock_state hy m)
    hE _).mp hl.1)
  exact neg_le.mp ((le_log_iff_exp_le hp).mpr hm)

theorem fcLimit_equal_input (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (he : X 0 = X 1)
    (hs : SharedRange (Y 0) (Y 1)) :
    fcLimit X Y ∅ = -log (commonRoot (Y 0) (Y 1)) := by
  have hp := (psd_root_positive (hy 0).1 (hy 1).1).mpr hs
  have hf := fcAt_empty_of_shared hx hy hs
  refine tendsto_nhds_unique (fcLimit_spec hx hy hf).1 ?_
  apply ((psd_root_limit (hy 0).1 (hy 1).1).log hp.ne').neg.congr'
  filter_upwards with n
  unfold fcBlockCost
  rw [fcCost_equal_input hx hy he hs,Real.log_rpow (fcBlock_mass_pos hy hs n)]
  ring

/-- At the exact threshold, one positive block exists precisely when the
single-copy root is itself an attainable common mass. -/
theorem fcLimit_equal_input_critical (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (he : X 0 = X 1)
    (hs : SharedRange (Y 0) (Y 1)) (hn : 0 < n) :
    plainBlocks (fcRows X (fcMass ∅ (fcLimit X Y ∅))) Y n n ↔
      commonRoot (Y 0) (Y 1) ∈ commonTraces (Y 0) (Y 1) := by
  have ht := (fcLimit_spec hx hy (fcAt_empty_of_shared hx hy hs)).2.1
  have hE : fcBlock X n 0 = fcBlock X n 1 := by unfold fcBlock; rw [he]
  have hp := (psd_root_positive (hy 0).1 (hy 1).1).mpr hs
  rw [show plainBlocks (fcRows X (fcMass ∅ (fcLimit X Y ∅))) Y n n ↔ _ from
    fcRows_power_iff hx (fcBlock_state hy n) ht n,
    fcAt_empty_iff_of_equal (fcBlock_state hx n) (fcBlock_state hy n) hE,
    fcBlock_traces,fcLimit_equal_input hx hy he hs,mul_neg,neg_neg,exp_nat_mul,exp_log hp]
  constructor
  · intro h
    exact (mass_saturation (hy 0).1 (hy 1).1 hn).mp
      (le_csSup ⟨_,subtrace_le⟩ h)
  · exact fun h => common_trace_tpow h n

end QuantumCommon
