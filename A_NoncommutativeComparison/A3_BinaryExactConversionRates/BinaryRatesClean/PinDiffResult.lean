import PinDiffCoupling
import PinDiffFrequency

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


theorem DiffWord.scaled [Finite L] (hy : (Y.val none).trace.re = 1)
    (g : DiffWord Y) : DiffBandScaled Y := by
  have inst : Nonempty Y.D := by
    by_contra! h
    simp [Matrix.trace] at hy
  obtain ⟨H,f⟩ := g
  intro η t hη ht
  obtain ⟨δ,d,l,p⟩ := diff_frequency Y ht
  obtain ⟨s₀,c,q⟩ := diff_couplings (Y:=Y) H ht
  obtain ⟨ε,e,b⟩ := f η δ s₀ hη d c
  refine ⟨ε,e,?_⟩
  filter_upwards [b,p] with n h u
  intro σ hs le
  obtain ⟨E,fE,G,s,a,v,o,z,k,r,m,j⟩ := h σ hs le
  have hi := diff_id_le (I:=Fin n → Y.D)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg n)))
  exact ⟨E,fE,G,exp (H*n*s) • massPower (tensorPowerMat (Y.val none) n) s,
    o,z,k,r.trans hi,m.trans hi,fun i => ⟨u G j i,q s a v n i⟩⟩

theorem DiffWord.recovery [Finite L] (hw : OpenPowers w) (hy : (Y.val none).trace.re = 1)
    (g : DiffWord Y) : DiffRecovery w Y :=
  (g.scaled hy).recovery hw hy

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    {k : ℕ} {R : ℝ}

open ArcOrder

theorem derivative_word (hS : HasAnchor S) (hB : HasAnchor B) (u : Charts S) (v : Charts B)
    (hk : 2 ≤ k)
    (inc : Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R)
    (band : ∀ b : ℕ, 0 < b → DiffWord ((chartPacket v hy hk).tensor b)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ D : Space (weight k) →+ ℝ, D (shift (weight k) 1) = 1 →
      (∀ (c : ℝ≥0) x, D (c • x) = (c:ℝ) * D x) →
      (∀ x y, D (x*y) = μ (nodes_open hk) x * D y + D x * μ (nodes_open hk) y) →
      (∀ x y, Below (weight k) x y → D x ≤ D y) →
      D (tag (weight k) (chartPacket u hs hk)) ≤
        R * D (tag (weight k) (chartPacket v hy hk)) := by
  let _ := nodes_finite hk
  exact derivative_slope hs hy hS hB u v hk inc fun b hb =>
    (band b hb).recovery (nodes_open hk) (diff_tensor_mass (chart_mass v hy hB hk) b)

end PinnedRates
#print axioms PinnedRates.DiffWord.scaled
#print axioms PinnedRates.DiffWord.recovery
#print axioms PinnedRates.derivative_word
