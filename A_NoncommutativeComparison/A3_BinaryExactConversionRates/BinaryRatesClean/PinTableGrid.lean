import PinTableScalar
import SinglePinSupply
import PinTableBounds

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

open WordFixed AnchorLift ArcOrder

def Increasing (hw : OpenPowers w) (X Y : Packet (Option L)) (R : ℝ) : Prop :=
  let _ := packetRing hw
  let _ := packetAlgebra hw
  ∀ f : Space w →+* ℝ, (∀ x, 0 ≤ f x) →
    (∀ (c : ℝ≥0) x, f (c • x) = c * f x) → 1 < f (shift w 1) →
    (∀ a b, Below w a b → f a ≤ f b) →
    log (f (tag w X)) / log (f (shift w 1)) ≤
      R * (log (f (tag w Y)) / log (f (shift w 1)))

theorem positive_powers [Finite L] (hw : OpenPowers w) {R : ℝ}
    (hx : (X.val none).trace.re = 1) (hy : (Y.val none).trace.re = 1)
    (d : Pins w Y (Packet.one (Option L))) (inc : Increasing hw X Y R)
    {a b : ℕ} (hb : (b:ℝ) ≤ R * a) : WeakPowers w (X.tensor a) (Y.tensor b) := by
  let _ := packetRing hw
  let _ := packetAlgebra hw
  have nx : μ hw (tag w X) = 1 := hx
  have ny : μ hw (tag w Y) = 1 := hy
  have nz (x : Space w) (n : μ hw x = 1) : x ≠ 0 := by
    intro h
    rw [h,map_zero] at n
    exact zero_ne_one n
  have : Nonempty (Y.tensor b).D := tag_nonempty hw (nz _ (by
    rw [← tag_tensor hw,map_pow,ny,one_pow]))
  apply weighted_powers hw
  rw [← tag_tensor hw,← tag_tensor hw]
  intro f h
  have mono (x y : Space w) (p : Below w x y) : f x ≤ f y := h x y (weighted_of_below p)
  have hn (x : Space w) : 0 ≤ f x := (map_zero f).symm.le.trans (h _ _ (weighted_zero hw x))
  have l : 1 ≤ f (shift w 1) := by
    have l := mono _ _ ((reset_order hw).mono (show (0:ℝ) ≤ 1 from zero_le_one))
    rwa [(reset_order hw).zero,map_one] at l
  rw [map_pow,map_pow]
  rcases l.eq_or_lt with g|g
  · rw [weighted_flat hw f mono g.symm _ nx,weighted_flat hw f mono g.symm _ ny,one_pow,one_pow]
  have fx := weighted_pos hw f h _ (nz _ nx)
  have fy := weighted_pos hw f h _ (nz _ ny)
  have low : log (f (tag w Y)) ≤ 0 :=
    Real.log_nonpos fy.le ((mono _ 1 (below_tag.mpr d)).trans (map_one f).le)
  have v := inc f hn (weighted_scalar f hn) g mono
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (log_pos g)] at v
  rw [← log_le_log_iff (pow_pos fx a) (pow_pos fy b),log_pow,log_pow]
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg a)).trans
    (by rw [← mul_assoc,mul_comm (a:ℝ) R];exact mul_le_mul_of_nonpos_right hb low)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    {k a b : ℕ} {R : ℝ}

theorem table_powers (hS : HasAnchor S) (hB : HasAnchor B) (u : Charts S) (v : Charts B)
    (hk : 2 ≤ k) (h : Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R)
    (hb : (b:ℝ) ≤ R * a) :
    WeakPowers (weight k) ((chartPacket u hs hk).tensor a) ((chartPacket v hy hk).tensor b) := by
  let _ := nodes_finite hk
  exact positive_powers (nodes_open hk) (chart_mass u hs hS hk) (chart_mass v hy hB hk)
    (chart_drop v hy hB hk) h hb

end PinnedRates
#print axioms PinnedRates.Increasing
#print axioms PinnedRates.positive_powers
#print axioms PinnedRates.table_powers
