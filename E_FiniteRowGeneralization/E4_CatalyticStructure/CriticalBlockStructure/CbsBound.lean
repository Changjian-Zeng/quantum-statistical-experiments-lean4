import CbsCost
import CbsPhysical

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D}

/-- A block admitting some family whose actual logarithmic cost is at most B. -/
def BoundedBlocks (X : T → Sq I) (Y : T → Sq D) (B : ℝ) (n m : ℕ) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    (∃ C : ℝ, AuxiliaryCost K C ∧ C ≤ B) ∧ fixedBlocks X Y K n m

theorem bounded_common {B : ℝ} {n m : ℕ} (h : BoundedBlocks X Y B n m) :
    commonCatalyticBlocks X Y n m := by
  obtain ⟨G,_,_,K,hk,sk,_,hf⟩ := h
  exact ⟨G,inferInstance,inferInstance,K,hk,sk,hf⟩

/-- One finite threshold, realized by a single family, suffices simultaneously
for all blocks of the given pair. No fixed dimension across experiments is asserted. -/
def UniformCover (X : T → Sq I) (Y : T → Sq D) : Prop :=
  ∃ (B : ℝ) (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    0 ≤ B ∧ (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    AuxiliaryCost K B ∧
    (∀ n m, commonCatalyticBlocks X Y n m ↔ fixedBlocks X Y K n m) ∧
    (∀ b : ℝ, B ≤ b → BoundedBlocks X Y b = commonCatalyticBlocks X Y)

theorem uniform_cover [Fintype T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (commonCatalyticBlocks X Y))
    (ha : Attained (commonCatalyticBlocks X Y)) :
    UniformCover X Y := by
  obtain ⟨G,_,_,K,hk,sk,h⟩ := critical_fixed hx hy hr ha
  obtain ⟨B,hB,hc⟩ := auxiliary_cost_exists hk sk
  refine ⟨B,G,inferInstance,inferInstance,K,hB,hk,sk,hc,h,?_⟩
  intro b hb
  funext n m
  exact propext ⟨bounded_common,fun hf =>
    ⟨G,inferInstance,inferInstance,K,hk,sk,⟨B,hc,hb⟩,(h n m).mp hf⟩⟩

end CriticalBlockStructure
