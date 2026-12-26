import QuantumCommon.RateSup
import QuantumCommon.RateEdges
import QuantumCommon.CoveredLimit
import QuantumCommon.PositiveOrder
import QuantumCommon.TransposeTest
import QuantumCommon.Operational
import QuantumCommon.BinaryPTP
import QuantumCommon.WordPower
import QuantumCommon.ChoiSDP
import QuantumCommon.CommonSupport
import QuantumCommon.RootFactor
import QuantumCommon.CommonRoot
import QuantumCommon.OverlapSharp
import QuantumCommon.OverlapLimit
import QuantumCommon.FixedMass
import QuantumCommon.ParallelDiagonal
import QuantumCommon.CongruencePair
import QuantumCommon.RootRate

noncomputable section
namespace OrderRates
open QuantumCommon BlockDiagMemory CatalystCenterPetz Filter
open scoped ENNReal Topology

theorem operational_forms {F : ℕ → ℕ → Prop} (h : coveredByStable F)
    (down : ∀ {n m k}, F n m → k ≤ m → F n k) :
    asymptoticRateOf F = sSup (ENNReal.ofReal '' blockSlopes F) ∧
    asymptoticRateOf F = sSup (ENNReal.ofReal '' eventualRates F) ∧
    (∀ r, EventuallyAchievesRate F r ↔ 0 ≤ r ∧ ∀ t, t < r → EventuallyFloor F t) ∧
    (BddAbove (blockSlopes F) →
      Tendsto (QRate.best F) atTop (𝓝 (sSup (blockSlopes F))) ∧
      sSup (eventualRates F) = sSup (blockSlopes F)) := by
  have t := rate_eq_floor_of_down h.1 down
  exact ⟨t.trans (ofReal_sup_eq_of_upper_eq (covered_upper h).symm),t,
    fun _ => strict_iff_lower_floors_of_down down,covered_limit h⟩

variable {I A B : Type} [Fintype A] [Fintype B]
def positive (X : I → Matrix A A ℂ) (Y : I → Matrix B B ℂ) (n m : ℕ) :=
  PositiveExact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m)

variable [DecidableEq A] [DecidableEq B]
theorem positive_forms (X : I → Matrix A A ℂ) (Y : I → Matrix B B ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (positive X Y) = sSup (ENNReal.ofReal '' eventualRates (positive X Y)) ∧
    (∀ r, EventuallyAchievesRate (positive X Y) r ↔
      0 ≤ r ∧ ∀ t, t < r → EventuallyFloor (positive X Y) t) ∧
    (coveredByStable (positive X Y) → asymptoticRateOf (positive X Y) =
      sSup (ENNReal.ofReal '' blockSlopes (positive X Y))) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have empty : ∀ n, positive X Y n 0 := fun n => exact_positive (hs.empty n)
  have down : ∀ {n m k}, positive X Y n m → k ≤ m → positive X Y n k := by
    intro n m k g l
    exact positive_exact_trans g (exact_positive (discard_power Y (fun i => (hy i).2) l))
  exact ⟨rate_eq_floor_of_down empty down,fun _ => strict_iff_lower_floors_of_down down,
    fun h => (operational_forms h down).1⟩

theorem domains (X : I → Matrix A A ℂ) (Y : I → Matrix B B ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    (∀ n m, plainBlocks X Y n m → positive X Y n m) ∧
    asymptoticRateOf (plainBlocks X Y) ≤ asymptoticRateOf (positive X Y) ∧
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' blockSlopes (plainBlocks X Y)) ∧
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' eventualRates (plainBlocks X Y)) ∧
    (BddAbove (blockSlopes (plainBlocks X Y)) →
      Tendsto (QRate.best (plainBlocks X Y)) atTop (𝓝 (sSup (blockSlopes (plainBlocks X Y))))) := by
  have h := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have cover : coveredByStable (plainBlocks X Y) :=
    ⟨h.empty,fun _ _ h0 => ⟨_,h,h0,fun _ _ a => a⟩⟩
  have step : ∀ n m, plainBlocks X Y n m → positive X Y n m := fun _ _ e => exact_positive e
  exact ⟨step,asymptoticRateOf_mono step,rate_eq_blocks h,rate_eq_floor h,
    fun b => (covered_limit cover b).1⟩

theorem distinct :
    (∃ (X Y : QuantumUnified.Experiment 2 3),
      PositiveExact X Y ∧ PositiveExact Y X ∧
      ¬QuantumUnified.ExactConvertible X Y ∧ ¬QuantumUnified.ExactConvertible Y X) ∧
    EventuallyAchievesRate parityBlocks 1 ∧ ¬EventuallyFloor parityBlocks 1 := by
  obtain ⟨_,_,p,q,u,v⟩ := q13_separation
  exact ⟨⟨_,_,(unified_ptp_iff _ _).mp p,(unified_ptp_iff _ _).mp q,u,v⟩,parity_strict_not_floor⟩

end OrderRates
