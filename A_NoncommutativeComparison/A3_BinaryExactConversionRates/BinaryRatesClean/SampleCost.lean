import LiftBound
import WordTransport
import CostLimit

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
include hz hy hZ hY

theorem sample_cost {C L d s : ℝ}
    (sx : SpectralFloor (WordFixed.compressed Z n 1) C)
    (sy : SpectralFloor (WordFixed.compressed Y n 1) C)
    (lp : 0 ≤ L) (near : NearZero Z L)
    (hp : 0 < h) (hl : h < 1) (small : h*L ≤ 1/5) (loss : n*(5*h*L^2) ≤ d)
    (np : 0 < n) (tp : 0 ≤ t) (dp : 0 ≤ d) (width : h*(C-t) ≤ d)
    (cap : ∀ e : ℕ, 0 < e → e ≤ (n+1)^(Fintype.card I^2) *
      (n+1)^(Fintype.card G^2) → t+d+log e ≤ s)
    (cmp : CompressedSamples Z Y n h t) :
    fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ s/n := by
  obtain ⟨w,u,Ψ,anch,weak⟩ := cmp
  obtain ⟨E,fe,de,ne,K,card,hk,dual⟩ := word_kraus w u Ψ
  have x := (word_exact Z n).2.2 hz
  have y := (word_exact Y n).2.2 hy
  have row := sampled_row x y w u dual 1 sx sy lp near hp small loss weak
  have sign := lift_row (mesh_row u.hi hk hp hl dp width row)
  have np' : (0:ℝ) < n := Nat.cast_pos.mpr np
  refine le_trans ?_ (div_le_div_of_nonneg_right (cap _ Fintype.card_pos card) np'.le)
  apply cost_limit hz hy hY np
  intro δ q
  obtain ⟨R,r,a⟩ := lift_cost (baseState w) sign (w.state x 1) (with_uniform (y 1))
    (w.j_iso 1) (common_isometry _ _ u.hi hk) (add_nonneg (add_nonneg tp dp) (log_dim E)) q
  exact ⟨R,r,fun k => fcAt_transport (exact_power (word_pre hz hZ w) k)
    (exact_power (word_post hy hY u dual anch) k) (a k)⟩

end AnchorLift
#print axioms AnchorLift.sample_cost
