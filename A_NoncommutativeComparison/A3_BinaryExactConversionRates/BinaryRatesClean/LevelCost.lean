import PinnedTransfer
import BothMeshes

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

open JointGrid
variable {k₀ : ℕ} {u : Charts Z} {v : Charts Y} {c : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
include hz hy hZ hY

omit hZ in
theorem level_tail (m : GridLevel u v k₀ c) (k : ℕ) (ge : k₀ ≤ k) (kt : 2 ≤ k)
    {ε : ℝ} (ep : 0 < ε) (M : ℕ) (mp : 0 < M) :
    ∃ n : ℕ, M ≤ n ∧ CompressedSamples Z Y n (1/k) ((c+ε)*n) := by
  obtain ⟨M',e,scale⟩ := env_cutoff ε ep (Fintype.card G ^ 2) 0 M
  obtain ⟨n,f,Γ,a,grid⟩ := m k ge kt (c+ε/2) (by linarith) M' (mp.trans_le e)
  obtain ⟨w⟩ := charts_exist (WordFixed.compressed Z n)
  obtain ⟨y⟩ := charts_exist (WordFixed.compressed Y n)
  have ny := word_nonempty hy (base_meet hy hY) y
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have g : GivenGrid u v n (1/k) (4*(c+ε/2)) := by
    refine ⟨Γ,a,fun s hs => ?_⟩
    rw [u.root_tensor hz, v.root_tensor hy]
    exact grid s hs
  refine ⟨n,e.trans f,weak_samples hz hy u v w y (by positivity) g ?_⟩
  have l := scale n f (Fintype.card y.F) Fintype.card_pos (by
    rw [pow_zero,mul_one]
    exact y.size.trans (card_pairClass G n))
  linarith only [l]

theorem level_cost (cp : 0 ≤ c) (m : GridLevel u v k₀ c) :
    fcLimit Z Y {0} ≤ c := by
  rw [← reverse_limit]
  exact mesh_bound hz hy hZ hY cp (k₀ := k₀)
    (fun k ge kt _ ep => level_tail hz hy hY m k ge kt ep)

theorem plan_cost (cp : 0 ≤ c) (p : PinnedPlan u v k₀ c) :
    fcLimit Z Y {0} ≤ c :=
  level_cost hz hy hZ hY cp (plan_level p)

end AnchorLift
#print axioms AnchorLift.level_tail
#print axioms AnchorLift.level_cost
#print axioms AnchorLift.plan_cost
