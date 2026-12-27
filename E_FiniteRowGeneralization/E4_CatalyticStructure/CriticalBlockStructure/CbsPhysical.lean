import CbsCritical
import CbsFixed

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D}

theorem ordinary_structure (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (plainBlocks X Y))
    (ht : asymptoticRateOf (plainBlocks X Y) ≠ ⊤) :
    (Attained (plainBlocks X Y) ↔
      (blockMonoid _ (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))).FG) ∧
    (Attained (plainBlocks X Y) ↔ PeriodData (plainBlocks X Y)) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  exact ⟨attained_iff_fg hs hr ht, attained_iff_period hs hr⟩

/-- A single common support family realizes exactly the original set of
feasible blocks. The channels for different blocks may differ. -/
theorem critical_fixed (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (commonCatalyticBlocks X Y))
    (ha : Attained (commonCatalyticBlocks X Y)) :
    SingleFamily X Y (fun H => ∀ n m, commonCatalyticBlocks X Y n m ↔ H n m) := by
  have hs := common_stable hx hy
  obtain ⟨a,b,hp⟩ := (attained_iff_peak hs hr).mp ha
  obtain ⟨G,_,_,K,hk,sk,h⟩ := common_fixed hx hy (peak_generated hs hp)
  exact ⟨G,inferInstance,inferInstance,K,hk,sk,fun n m =>
    ⟨h n m,fun hf => ⟨G,inferInstance,inferInstance,K,hk,sk,hf⟩⟩⟩

theorem catalytic_structure (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (commonCatalyticBlocks X Y))
    (ht : asymptoticRateOf (commonCatalyticBlocks X Y) ≠ ⊤) :
    (Attained (commonCatalyticBlocks X Y) ↔ (blockMonoid _ (common_stable hx hy)).FG) ∧
    (Attained (commonCatalyticBlocks X Y) ↔ PeriodData (commonCatalyticBlocks X Y)) ∧
    (Attained (commonCatalyticBlocks X Y) →
      SingleFamily X Y (fun H => ∀ n m, commonCatalyticBlocks X Y n m ↔ H n m)) := by
  have hs := common_stable hx hy
  exact ⟨attained_iff_fg hs hr ht, attained_iff_period hs hr, critical_fixed hx hy hr⟩

end CriticalBlockStructure
