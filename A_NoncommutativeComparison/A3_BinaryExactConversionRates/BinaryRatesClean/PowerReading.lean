import ChartTrace
import ReadRate

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : ℝ} {k₀ : ℕ}

def PowerReadings (u : Charts Z) (v : Charts Y)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (R : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∀ f : Packet (Slots k) → ℝ, Reading (powerAt k) f →
    f (chartPacket u hz hk) ≤ f (chartPacket v hy hk) ^ R

theorem power_block {u : Charts Z} {v : Charts Y}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (Y i)}
    {a b : ℕ} (hm : HasMeet Y) (rd : PowerReadings u v hz hy R k₀)
    (le : (b:ℝ) ≤ R*a) : BlockReadings u v hz hy a b k₀ := by
  intro k hmin hk f rf
  let _ := slots_finite hk
  have ne : Nonempty (chartPacket v hy hk).D := v.nonempty hm
  have pos := read_pos (slots_open hk) rf (chartPacket v hy hk)
  have up := chart_le_one v hy hk rf
  have step := rpow_le_rpow_of_exponent_ge pos up le
  rw [rpow_mul_natCast pos.le,rpow_natCast] at step
  exact (pow_le_pow_left₀ (read_nonneg (slots_open hk) rf _) (rd k hmin hk f rf) a).trans step

end JointGrid
#print axioms JointGrid.PowerReadings
#print axioms JointGrid.power_block