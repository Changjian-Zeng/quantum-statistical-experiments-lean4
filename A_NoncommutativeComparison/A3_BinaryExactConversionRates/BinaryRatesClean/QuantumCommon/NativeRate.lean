import QuantumCommon.ChoiceRate
import CatalystCenterPetz.CatalystCenterReduction

/-! Identify the operational relations before taking any order limits. -/
namespace QuantumCommon
open CatalystCenterPetz
open scoped ENNReal
variable {h a b d : ℕ} (X : Experiment h a) (Y : Experiment h b) (K : Experiment h d)

theorem plain_rate_native :
    unassistedAsymptoticRate X Y = asymptoticRateOf (plainBlocks X Y) := by
  unfold unassistedAsymptoticRate
  apply congrArg asymptoticRateOf
  funext n m
  exact propext (center_block_iff X Y n m)

theorem fixed_rate_native :
    catalyticAsymptoticRate X Y K = asymptoticRateOf (fixedBlocks X Y K) := by
  unfold catalyticAsymptoticRate
  apply congrArg asymptoticRateOf
  funext n m
  exact propext (center_fixed_iff X Y K n m)

theorem plain_native_stable (hx : IsValidExperiment X) (hy : IsValidExperiment Y) :
    BlockStable (plainBlocks X Y) :=
  plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)

theorem fixed_native_stable (hx : IsValidExperiment X) (hy : IsValidExperiment Y) :
    BlockStable (fixedBlocks X Y K) :=
  fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)

def activeBlocks (T : Finset (Fin h)) : ℕ → ℕ → Prop :=
  plainBlocks (fun i : ↥T => X i) (fun i : ↥T => Y i)

theorem active_stable (T : Finset (Fin h)) (hx : IsValidExperiment X) (hy : IsValidExperiment Y) :
    BlockStable (activeBlocks X Y T) :=
  plain_stable (fun i : ↥T => X i) (fun i : ↥T => Y i)
    (fun i => (hx i).2) (fun i => (hy i).2)

end QuantumCommon
