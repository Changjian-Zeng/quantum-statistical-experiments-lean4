import SampleCost
import MeshChoose
import WeakGrid
import BaseValid
import LiftRate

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

def MeshAt (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (k₀ : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, 0 < M →
    ∃ n : ℕ, M ≤ n ∧ CompressedSamples Z Y n (1/k) ((c+ε)*n)

theorem mesh_bound {k₀ : ℕ} {c : ℝ} (cp : 0 ≤ c) (m : MeshAt Z Y k₀ c) :
    fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ c := by
  obtain ⟨L,lp,near⟩ := word_source hz
  obtain ⟨A,_,x⟩ := word_bound hz
  obtain ⟨B,_,y⟩ := word_bound hy
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨k,M,ge,kt,mp,f⟩ := choose_mesh L (max A B)
    (Fintype.card I^2) (Fintype.card G^2) k₀ ep
  obtain ⟨n,np,cmp⟩ := m k ge kt (ε/4) (by positivity) M mp
  obtain ⟨d,dp,small,width,loss,cap⟩ := f n np
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr (mp.trans_le np)
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp : (0:ℝ) < 1 / k := by positivity
  have hl : (1:ℝ) / k < 1 := (div_lt_one (by positivity)).mpr kp
  have u : 1 / (k:ℝ) * (n * max A B - (c+ε/4)*n) ≤ d :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hp.le) width
  have w := sample_cost hz hy hZ hY (C := n*max A B) (s := (c+ε)*n)
    ((x n 1).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) nn.le))
    ((y n 1).mono (mul_le_mul_of_nonneg_left (le_max_right _ _) nn.le))
    lp near hp hl small loss (mp.trans_le np) (by positivity) dp u
    (fun e pe h => by linarith only [cap e pe h]) cmp
  rwa [mul_div_cancel_right₀ _ nn.ne'] at w

omit hZ in
theorem pinned_samples {u : Charts Z} {v : Charts Y} {k₀ : ℕ}
    (g : PinnedGrid u v k₀) : MeshAt Z Y k₀ 0 := by
  intro k ge kt ε ep M mp
  rw [zero_add]
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  apply weak_supplies hz hy (base_meet hy hY) u v (by positivity) ep _ M mp
  intro m p
  obtain ⟨n,le,Γ,a,e⟩ := g k ge kt (ε/4) (by positivity) m p
  refine ⟨n,le,Γ,a,fun s hs => ?_⟩
  rw [u.root_tensor hz, v.root_tensor hy]
  simpa only [show 4*(ε/4) = ε by ring] using e s hs

theorem pinned_zero {u : Charts Z} {v : Charts Y} {k₀ : ℕ}
    (g : PinnedGrid u v k₀) : fcLimit (reverseRows Z) (reverseRows Y) {1} = 0 :=
  le_antisymm (mesh_bound hz hy hZ hY le_rfl (pinned_samples hz hy hY g))
    (fcLimit_spec (reverse_state hz) (reverse_state hy)
      (fcAt_one_of_range (reverse_state hz) (reverse_state hy) hY)).2.1

omit hZ in
theorem pinned_strict (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {u : Charts (fcBlock Z a)} {v : Charts (fcBlock Y b)} {k₀ : ℕ} (supply : PinnedGrid u v k₀)
    {r : ℝ} (hr : 0 ≤ r) (lt : r*a < b) : EventuallyFloor (plainBlocks Z Y) r :=
  pinned_rate hz hy p hY ha hb
    (pinned_zero (fcBlock_state hz a) (fcBlock_state hy b)
      (tensor_range_mono p.le a) (tensor_range_mono hY b) supply) hr lt

end AnchorLift
#print axioms AnchorLift.MeshAt
#print axioms AnchorLift.mesh_bound
#print axioms AnchorLift.pinned_samples
#print axioms AnchorLift.pinned_zero
#print axioms AnchorLift.pinned_strict
