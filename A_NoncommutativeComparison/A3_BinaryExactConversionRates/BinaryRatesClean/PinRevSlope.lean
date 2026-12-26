import PinRevOrdinary
import PinRevTransfer
import PinnedTests
import PinTableBounds
import AnchorColumns

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open WordFixed ArcOrder AnchorLift
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k : ℕ} {R : ℝ}
    {f : Packet (Option (PinnedRates.Nodes k)) → ℝ}

def samples (k : ℕ) (j : Active (PinnedRates.weight k)) := PinnedRates.weight k j.val

theorem chart_read (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (hk : 2 ≤ k)
    (r : Reverse (PinnedRates.weight k) f) :
    evaluate (PinnedRates.weight k) f (anchorInput u hz (samples k)) =
      f (PinnedRates.chartPacket u hz hk) := by
  apply same_rows (PinnedRates.nodes_open hk) r (rows_pos (anchorInput u hz (samples k)).hp)
    (PinnedRates.chartPacket u hz hk).hp
  · exact form_base hz u
  intro i hi
  rw [row_some i hi]
  let A := u.form 0 (-1)
  let B := u.form 1 i.val
  have hp : A.PosDef := chart_definite u hz 0 (-1)
  change restored A (CFC.sqrt A * B * CFC.sqrt A) = CFC.sqrt B
  rw [restored,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp (form_root_mul_inv hp),
    Matrix.one_mul,Matrix.mul_assoc,form_root_mul_inv hp,Matrix.mul_one]

theorem upper_read (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : HasAnchor Z) (hY : HasAnchor Y) (u : Charts Z) (v : Charts Y) (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (upperValues u v hz hy))
    (r : Reverse (PinnedRates.weight k) f) :
    R * log (f (PinnedRates.chartPacket v hy hk)) ≤ log (f (PinnedRates.chartPacket u hz hk)) := by
  let _ : Finite (PinnedRates.Nodes k) := PinnedRates.nodes_finite hk
  let _ : Fintype (Active (PinnedRates.weight k)) := Fintype.ofFinite _
  let _ : Nonempty (anchorInput u hz (samples k)).D := u.nonempty (base_meet hz hZ)
  let _ : Nonempty (anchorInput v hy (samples k)).D := v.nonempty (base_meet hy hY)
  obtain ⟨c,hc,d⟩ := ordinary (PinnedRates.nodes_open hk) r
  rw [← chart_read hy v hk r,← chart_read hz u hk r]
  have a : ∀ i, 0 < samples k i := fun i => i.property
  have b : ∀ i, samples k i < 1 := fun i => (PinnedRates.nodes_open hk i.val).2.1
  exact upper_transfer hc d (PinnedRates.table_upper hz hy u v hZ hY hr p (samples k) a b)

end PinRev
#print axioms PinRev.samples
#print axioms PinRev.chart_read
#print axioms PinRev.upper_read

namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory Real WordFixed ArcOrder
open scoped MatrixOrder ComplexOrder NNReal
set_option maxHeartbeats 1500000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k : ℕ} {R : ℝ}

theorem negative_slope (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : HasAnchor Z) (hY : HasAnchor Y) (u : Charts Z) (v : Charts Y) (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (upperValues u v hz hy)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ σ : Space (weight k) →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) a, σ (c • a) = (c:ℝ) * σ a) →
      σ (shift (weight k) 1) < 1 →
      (∀ a b, Below (weight k) a b → σ b ≤ σ a) →
      log (σ (tag (weight k) (chartPacket u hz hk))) / log (σ (shift (weight k) 1)) ≤
        R * (log (σ (tag (weight k) (chartPacket v hy hk))) / log (σ (shift (weight k) 1))) := by
  intro inst alg σ hn hs lt hm
  have r := PinRev.reverse_char (nodes_open hk) σ hn hs hm
  have q : 0 < σ (shift (weight k) 1) := PinRev.shift_pos (nodes_open hk) r 1
  rw [← mul_div_assoc,div_eq_mul_inv,div_eq_mul_inv]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (log_neg q lt).le)
  exact PinRev.upper_read hz hy hZ hY u v hk hr p r

end PinnedRates
#print axioms PinnedRates.negative_slope