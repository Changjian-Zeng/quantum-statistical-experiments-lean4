import FcbZClasses
import FcbRestricted

namespace FixedCatalystBridge
open QuantumCommon QCert BlockDiagMemory CatalystCenterPetz CatalyticStructure
open CentralTargetRates DirectionalCalibration NoncommutingTargetRates
open scoped ENNReal

variable {T I D : Type} [Fintype T] [Nonempty T]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem prepared_blocks_rate (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (preparedBlocks X Y) = asymptoticRateOf (plainBlocks X Y) := by
  have h := block_class_inclusions hx hy
  have incl (n m : ℕ) (e : plainBlocks X Y n m) : preparedBlocks X Y n m :=
    h.2 n m (h.1 n m e)
  have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hd : ∀ {n m k}, preparedBlocks X Y n m → k ≤ m → preparedBlocks X Y n k := by
    rintro n m k ⟨G,_,_,K,hk,hp,e⟩ hl
    exact ⟨G,_,_,K,hk,hp,(fixed_stable X Y K (fun i => (hx i).2)
      (fun i => (hy i).2)).down e hl⟩
  rw [rate_eq_floor_of_down (fun n => incl n 0 (st.empty n)) hd,rate_eq_floor st]
  apply ofReal_sup_eq_of_upper_eq
  refine Set.Subset.antisymm (upperBounds_mono_set ?_) ?_
  · rintro r ⟨hr,N,hn⟩
    exact ⟨hr,N,fun n hN => incl n _ (hn n hN)⟩
  intro r hr s hs
  rw [← block_upper_eq st] at hr
  exact eventual_le_block_bound (prepared_bound hx hy hr) hs.2

theorem three_class_rates [DecidableEq T] [Nonempty I] [Nonempty D]
    {τ : Sq I} {σ : Sq D} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    asymptoticRateOf (preparedBlocks X Y) = asymptoticRateOf (commonCatalyticBlocks X Y) ∧
    asymptoticRateOf (commonCatalyticBlocks X Y) = asymptoticRateOf (plainBlocks X Y) ∧
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y ∧
    freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
      PacketSystems.arcInf (PacketSystems.inside hx hτ t) (PacketSystems.inside hy hσ b) := by
  have h := common_catalytic_rate hx hy hτ hσ
  exact ⟨(prepared_blocks_rate hx hy).trans h.1.symm,h⟩

end FixedCatalystBridge
