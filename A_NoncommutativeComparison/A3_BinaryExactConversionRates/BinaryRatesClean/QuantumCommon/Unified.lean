import QuantumCommon.RateSup
import QuantumCommon.NativeRate
import QuantumCommon.CenterEntry

/-! Rate identities in the same word-indexed, common-channel model. -/
namespace QuantumCommon
open CatalystCenterPetz
open scoped ENNReal

variable {h a b d : ℕ} (X : Experiment h a) (Y : Experiment h b) (K : Experiment h d)

/-- Use the same common channel on all active rows, before taking suprema. -/
theorem subset_rate_native (T : Finset (Fin h)) :
    subsetAsymptoticRate T X Y = asymptoticRateOf (activeBlocks X Y T) := by
  unfold subsetAsymptoticRate
  apply congrArg asymptoticRateOf
  funext n m
  exact propext (center_subset_iff T X Y n m)

theorem plain_rate_forms (hx : IsValidExperiment X) (hy : IsValidExperiment Y) :
    unassistedAsymptoticRate X Y = sSup (ENNReal.ofReal '' blockSlopes (plainBlocks X Y)) ∧
    unassistedAsymptoticRate X Y = sSup (ENNReal.ofReal '' eventualRates (plainBlocks X Y)) := by
  rw [plain_rate_native]
  exact ⟨rate_eq_blocks (plain_native_stable X Y hx hy),
    rate_eq_floor (plain_native_stable X Y hx hy)⟩

theorem fixed_rate_forms (hx : IsValidExperiment X) (hy : IsValidExperiment Y) :
    catalyticAsymptoticRate X Y K = sSup (ENNReal.ofReal '' blockSlopes (fixedBlocks X Y K)) ∧
    catalyticAsymptoticRate X Y K = sSup (ENNReal.ofReal '' eventualRates (fixedBlocks X Y K)) := by
  rw [fixed_rate_native]
  exact ⟨rate_eq_blocks (fixed_native_stable X Y K hx hy),
    rate_eq_floor (fixed_native_stable X Y K hx hy)⟩

theorem subset_rate_forms (T : Finset (Fin h)) (hx : IsValidExperiment X)
    (hy : IsValidExperiment Y) :
    subsetAsymptoticRate T X Y = sSup (ENNReal.ofReal '' blockSlopes (activeBlocks X Y T)) ∧
    subsetAsymptoticRate T X Y = sSup (ENNReal.ofReal '' eventualRates (activeBlocks X Y T)) := by
  rw [subset_rate_native]
  exact ⟨rate_eq_blocks (active_stable X Y T hx hy),
    rate_eq_floor (active_stable X Y T hx hy)⟩

/-- The same minimal central decomposition works for both conventions.
No decomposition or finite upper bound needs to be supplied. -/
theorem center_rate_forms (hb : 0 < b) (hd : 0 < d) (hx : IsFaithfulExperiment X)
    (hi : Function.Injective X) (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K,
      (sSup (ENNReal.ofReal '' blockSlopes (fixedBlocks X Y K)) =
        ⨅ j : Fin D.m, sSup (ENNReal.ofReal '' blockSlopes (activeBlocks X Y (D.activeSet j)))) ∧
      (sSup (ENNReal.ofReal '' eventualRates (fixedBlocks X Y K)) =
        ⨅ j : Fin D.m, sSup (ENNReal.ofReal '' eventualRates (activeBlocks X Y (D.activeSet j)))) := by
  obtain ⟨D, hD⟩ := center_entry hb hd X hx hi Y hy K hk
  obtain ⟨hs, hf⟩ := fixed_rate_forms X Y K hx.isValid hy
  refine ⟨D, hs.symm.trans (hD.trans ?_), hf.symm.trans (hD.trans ?_)⟩
  · exact iInf_congr (fun j => (subset_rate_forms X Y (D.activeSet j) hx.isValid hy).1)
  · exact iInf_congr (fun j => (subset_rate_forms X Y (D.activeSet j) hx.isValid hy).2)

end QuantumCommon
