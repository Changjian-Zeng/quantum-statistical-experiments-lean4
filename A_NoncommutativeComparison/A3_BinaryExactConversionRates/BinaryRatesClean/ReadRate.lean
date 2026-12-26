import SeparatePackets
import ChartTensor
import SquareFactor
import ReadScale
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open scoped NNReal
variable {L : Type} {w : L → ℝ}

open WordFixed
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r R : ℝ} {k₀ a b : ℕ}

theorem complete_powers [Finite L] {X Y : Packet L} [Nonempty Y.D]
    (hw : OpenPowers w) (wp : ∃ i, 0 < w i) (h : AllReadings w X Y) :
    ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η :=
  fun _ hη => remove_aux hw (half_lt_self hη)
    (auxiliary_of_readings hw wp h (half_pos hη))

def BlockReadings (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (a b k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∀ f : Packet (Slots k) → ℝ, Reading (powerAt k) f →
    f (chartPacket u hz hk) ^ a ≤ f (chartPacket v hy hk) ^ b

theorem original_grid (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hm : HasMeet Y) (rd : BlockReadings u v hz hy a b k₀) :
    GridSupply (blockChart u a) (blockChart v b) k₀ := by
  apply grid_of_aux
  intro k kmin hk t ht
  let _ := slots_finite hk
  let X := chartPacket (blockChart u a) (fcBlock_state hz a) hk
  let B := chartPacket (blockChart v b) (fcBlock_state hy b) hk
  have ne : Nonempty B.D := (blockChart v b).nonempty (hm.power b)
  have p : AllReadings (powerAt k) X B := by
    intro f rf
    exact (block_read hk rf u hz a).trans_le
      ((rd k kmin hk f rf).trans_eq (block_read hk rf v hy b).symm)
  exact auxiliary_of_readings (slots_open hk) (slots_positive hk) p ht

theorem rate_of_readings [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y} (rd : BlockReadings u v hz hy a b k₀)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r :=
  rate_from_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (original_grid u v hz hy hm rd) hr hab

def LogReadings (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (R : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∀ f : Packet (Slots k) → ℝ, Reading (powerAt k) f →
    R * (-log (f (chartPacket v hy hk))) ≤ -log (f (chartPacket u hz hk))

theorem rate_of_inner [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y}
    (rd : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∃ k₀, LogReadings u v hz hy ρ k₀)
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨a,b,ha,hb,lo,hi,comp⟩ := square_pair hy hny sq hr lt
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨k₀,p⟩ := rd ((b:ℝ)/a) (by positivity) ((div_lt_iff₀ ap).mpr hi)
  refine rate_of_readings hz hy hnz hny h₀ h₁ ha hb comp hm
    (u := u) (v := v) (k₀ := k₀) ?_ hr lo
  intro k hk kt f rf
  let _ := slots_finite kt
  let X := chartPacket u hz kt
  let B := chartPacket v hy kt
  have nb : Nonempty B.D := v.nonempty hm
  have pos := read_pos (slots_open kt) rf B
  rcases (read_nonneg (slots_open kt) rf X).eq_or_lt with z|xp
  · change f X ^ a ≤ f B ^ b
    rw [← z,zero_pow ha.ne']
    exact (pow_pos pos b).le
  apply (log_factor xp pos a b).mpr
  have t := p k hk kt f rf
  rw [div_mul_eq_mul_div] at t
  simpa only [mul_comm _ (a:ℝ)] using (div_le_iff₀ ap).mp t

end JointGrid
#print axioms JointGrid.complete_powers
#print axioms JointGrid.BlockReadings
#print axioms JointGrid.original_grid
#print axioms JointGrid.rate_of_readings
#print axioms JointGrid.LogReadings
#print axioms JointGrid.rate_of_inner
