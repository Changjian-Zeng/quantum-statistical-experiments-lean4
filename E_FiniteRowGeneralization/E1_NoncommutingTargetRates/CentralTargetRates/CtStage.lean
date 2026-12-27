import CtSplit
import CtMartRare
import CtResetSlots

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open scoped Classical
variable [Fintype D] [DecidableEq D] {k m : ℕ}
local notation "W" => Fin m → D
local notation "U" => Fin k → D
local notation "H" => Unit ⊕ Fin k
open scoped Matrix.Norms.L2Operator

structure Stage (Y : T → Sq J) (B : D → Sq J) (z : T → D → ℝ)
    (ρ : T → D → Sq J) (A : Set D) (S : W → Fin (k+1) ↪o Fin m)
    (R : W → Fin k ↪o Fin m) (ξ : ℝ) (Z : T → Sq I)
    (F : T → U → Sq (Fin k → J)) : Prop where
  pos : ∀ i u, (F i u).PosSemidef
  fixed : ∀ i u, SlotTensor (B ∘ u) * F i u = F i u
  off : ∀ i u, (∃ j, B (u j) * Y i = 0) → F i u = 0
  dist : ∀ i u, ‖F i u - (TailMass (z i) A R u : ℂ) • SlotTensor (ρ i ∘ u)‖ ≤ 8*ξ
  tr : ∀ i u, |(F i u).trace.re - TailMass (z i) A R u| ≤ 8*ξ
  build : ∀ p : U → H → ℝ, (∀ v a, 0 ≤ p v a) → (∀ v, ∑ a, p v a = 1) →
    ∃ L : U → CPMap I (Fin k → J), (∑ u, (L u).krausSum) = 1 ∧
      ∀ u i, (L u).apply (Z i) = F i u +
        (((1-ξ)*SlotMass (PickMass (z i) A S) p u : ℝ) : ℂ) • SlotTensor (ρ i ∘ u)

end CentralTargetRates
