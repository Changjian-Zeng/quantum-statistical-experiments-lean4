import PinnedTests
import PositiveOrder
import NegativeOrder
import ChannelBound

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

structure PinDifferential (hw : OpenPowers w) where
  val : let _ := packetRing hw
        Space w →+ ℝ
  norm : val (shift w 1) = 1
  scalar : let _ := packetRing hw
           let _ := packetAlgebra hw
           ∀ (c : ℝ≥0) (x : Space w), val (c • x) = (c:ℝ) * val x
  prod : let _ := packetRing hw
         ∀ a b, val (a*b) = μ hw a * val b + val a * μ hw b
  mono : ∀ a b, Below w a b → val a ≤ val b

namespace PinDifferential
variable {hw : OpenPowers w} (d : PinDifferential hw)

def read (X : Packet (Option L)) := d.val (tag w X)

theorem compare (p : Pins w X Y) : d.read X ≤ d.read Y :=
  d.mono _ _ (below_tag.mpr p)

theorem read_sum (X Y : Packet (Option L)) : d.read (X.sum Y) = d.read X + d.read Y := by
  let _ := packetRing hw
  exact map_add d.val (tag w X) (tag w Y)

theorem read_scale {z : ℝ≥0} (hz : 0 < z) (X : Packet (Option L)) :
    d.read (scale w hz X) = (z:ℝ) * d.read X := by
  let _ := packetRing hw
  let _ := packetAlgebra hw
  unfold read
  rw [← smul_tag hw hz,d.scalar]

theorem read_tensor (hx : (X.val none).trace.re = 1) (n : ℕ) :
    d.read (X.tensor n) = (n:ℝ) * d.read X := by
  let _ := packetRing hw
  unfold read
  rw [← tag_tensor hw X n]
  exact single_deriv (x := tag w X) d.val d.prod hx n

theorem read_shift (t : ℝ) : d.read (shiftPacket w t) = t := by
  let _ := packetRing hw
  let f := fun s => d.read (shiftPacket w s)
  have h (s : ℝ) : μ hw (tag w (shiftPacket w s)) = 1 := by
    change (1 : Sq Unit).trace.re = 1
    simp
  have a (s t : ℝ) : f (s+t) = f s + f t := by
    unfold f read
    rw [tag_eq.mpr (shift_add hw s t)]
    change d.val (tag w (shiftPacket w s) * tag w (shiftPacket w t)) = _
    rw [d.prod,h,h,one_mul,mul_one,add_comm]
  have p (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f s := by
    have z := a 0 0
    rw [zero_add] at z
    exact le_trans (by linarith only [z] : 0 ≤ f 0) (d.compare (shift_mono hw hs))
  exact (positive_additive f a p t).trans (by rw [show f 1 = 1 from d.norm,one_mul])

theorem read_shifted (X : Packet (Option L)) (t : ℝ) :
    d.read (shifted w t X) = d.read X + t * (X.val none).trace.re := by
  let _ := packetRing hw
  have h : μ hw (tag w (shiftPacket w t)) = 1 := by
    change (1 : Sq Unit).trace.re = 1
    simp
  unfold read
  rw [← tag_eq.mpr (shift_act hw X t)]
  change d.val (tag w (shiftPacket w t) * tag w X) = _
  rw [d.prod,h,one_mul,μ_tag,show d.val (tag w (shiftPacket w t)) = t from d.read_shift t]

theorem channel (Φ : CPTPMap X.D Y.D) (p : Φ.apply (X.val none) = Y.val none)
    (q : ∀ i, Full Φ (X.val (some i)) (Y.val (some i)) (w i) t) :
    d.read X ≤ d.read Y + t * (Y.val none).trace.re := by
  rw [← d.read_shifted]
  exact d.compare ⟨Φ,p,fun i => (JointGrid.full_scale (hw i).2.1).mpr (q i)⟩

end PinDifferential

end PinnedRates
#print axioms PinnedRates.PinDifferential
#print axioms PinnedRates.PinDifferential.read
#print axioms PinnedRates.PinDifferential.compare
#print axioms PinnedRates.PinDifferential.read_sum
#print axioms PinnedRates.PinDifferential.read_scale
#print axioms PinnedRates.PinDifferential.read_tensor
#print axioms PinnedRates.PinDifferential.read_shift
#print axioms PinnedRates.PinDifferential.read_shifted
#print axioms PinnedRates.PinDifferential.channel