import PinDiffBound
import PinTableGrid

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

theorem diff_cut {x y R : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (p : ∀ a b : ℕ, 0 < a → 0 < b → (b:ℝ) ≤ R*a → (a:ℝ)*x ≤ b*y) :
    x ≤ R*y := by
  rcases hy.eq_or_lt with e|e
  · rwa [e,mul_zero]
  by_contra! h
  have top : x/y < R := (div_lt_iff_of_neg e).mpr h
  obtain ⟨a,b,ha,hb,lo,hi⟩ := single_rational (div_nonneg_of_nonpos hx hy) top
  rw [div_mul_eq_mul_div,div_lt_iff_of_neg e,mul_comm x] at lo
  exact lo.not_ge (p a b ha hb hi.le)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    {k : ℕ} {R : ℝ}

theorem diff_tensor_mass (hx : (X.val none).trace.re = 1) (n : ℕ) :
    ((X.tensor n).val none).trace.re = 1 := by
  have t := (tensorPowerMat_isQuantumState (diff_state X hx) n).2
  exact congrArg Complex.re t

theorem PinDifferential.nonpos {hw : OpenPowers w} (d : PinDifferential hw)
    (p : Pins w X (Packet.one (Option L))) : d.read X ≤ 0 := by
  have h := d.compare (p.trans (shift_zero hw).2)
  rwa [d.read_shift] at h

open ArcOrder

theorem derivative_slope (hS : HasAnchor S) (hB : HasAnchor B) (u : Charts S) (v : Charts B)
    (hk : 2 ≤ k)
    (inc : Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R)
    (repair : ∀ b : ℕ, 0 < b → DiffRecovery (weight k) ((chartPacket v hy hk).tensor b)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ D : Space (weight k) →+ ℝ, D (shift (weight k) 1) = 1 →
      (∀ (c : ℝ≥0) x, D (c • x) = (c:ℝ) * D x) →
      (∀ x y, D (x*y) = μ (nodes_open hk) x * D y + D x * μ (nodes_open hk) y) →
      (∀ x y, Below (weight k) x y → D x ≤ D y) →
      D (tag (weight k) (chartPacket u hs hk)) ≤
        R * D (tag (weight k) (chartPacket v hy hk)) := by
  intro inst alg D hD hsc hmul hmono
  let _ := nodes_finite hk
  let d : PinDifferential (nodes_open hk) := ⟨D,hD,hsc,hmul,hmono⟩
  have x := chart_mass u hs hS hk
  have y := chart_mass v hy hB hk
  apply diff_cut (d.nonpos (chart_drop u hs hS hk)) (d.nonpos (chart_drop v hy hB hk))
  intro a b _ hb h
  have g := d.weak_bound (diff_tensor_mass x a) (diff_tensor_mass y b)
    (table_powers hs hy hS hB u v hk inc h) (repair b hb)
  rwa [d.read_tensor x,d.read_tensor y] at g

end PinnedRates
#print axioms PinnedRates.diff_cut
#print axioms PinnedRates.diff_tensor_mass
#print axioms PinnedRates.PinDifferential.nonpos
#print axioms PinnedRates.derivative_slope