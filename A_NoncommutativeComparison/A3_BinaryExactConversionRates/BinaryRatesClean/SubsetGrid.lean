import OneNegative
import ReadingConclusion

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

theorem subset_grid_iff {L : Type} [Finite L] {w : L → ℝ} {X Y : Packet L}
    [Nonempty Y.D] (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    CheckSubsets w X Y (fun a b => a ≤ b) ↔
      ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η := by
  obtain ⟨a,b⟩ := fixed_equiv (X := X) (Y := Y) hw wp
  exact (check_iff (X := X) (Y := Y) (p := fun a b => a ≤ b) hw).symm.trans (a.trans b)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {a b k₀ : ℕ}

def SubsetBlocks (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (a b k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ ht : 2 ≤ k, CheckSubsets (powerAt k)
    (chartPacket u hz ht) (chartPacket v hy ht) (fun x y => x ^ a ≤ y ^ b)

theorem subset_blocks_iff {u : Charts Z} {v : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)} :
    SubsetBlocks u v hz hy a b k₀ ↔ BlockReadings u v hz hy a b k₀ := by
  unfold SubsetBlocks BlockReadings
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun ht => ?_
  let _ := slots_finite ht
  exact (check_iff (X := chartPacket u hz ht) (Y := chartPacket v hy ht)
    (p := fun x y => x ^ a ≤ y ^ b) (slots_open ht)).symm

end SingleSign
#print axioms SingleSign.subset_grid_iff
#print axioms SingleSign.SubsetBlocks
#print axioms SingleSign.subset_blocks_iff
