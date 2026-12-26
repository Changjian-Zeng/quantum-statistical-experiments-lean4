import LimitSample
import MeshScale
import ScaledMeet
import ScaledKraus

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

theorem physical_sample {r t : ℝ} (hp : 0 < h) (rt : r ≤ t)
    (a : FcAt (fcBlock (reverseRows Z) n) (fcBlock (reverseRows Y) n) {1} r)
    (cap : ∀ e : ℕ, 0 < e → e ≤ (n+1)^(Fintype.card I ^ 2)*(n+1)^(Fintype.card G ^ 2) →
      Real.log e ≤ h*(t-r)) :
    CompressedSamples Z Y n h t := by
  obtain ⟨E,fe,de,ne,K,card,hk,ha,hb⟩ := scaled_kraus hz hy a
  obtain ⟨u⟩ := charts_exist (WordFixed.compressed Z n)
  obtain ⟨v⟩ := charts_exist (WordFixed.compressed Y n)
  have x := (word_exact Z n).2.2 hz
  have y := (word_exact Y n).2.2 hy
  obtain ⟨L,M,cl,cm,anc,link⟩ := scaled_restriction x y
    (compressed_range hz hZ n) (compressed_range hy hY n) u v hk ha hb
  let Ψ := RegularBridge.kraus_channel M cm
  refine ⟨u,v,Ψ,(kraus_channel_apply cm _).trans anc,?_⟩
  apply mesh_scale hp Fintype.card_pos rt (cap _ Fintype.card_pos card)
    (u.form_pos x 1) (fun s => dual_nonneg Ψ (v.form_pos y 1 s))
  intro s hs hu
  unfold Ψ
  rw [regular_dual,regular_dual]
  exact scaled_meet x y u v cl link hs hu

theorem mesh_tail {c : ℝ} (cost : fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ c)
    {ε : ℝ} (hp : 0 < h) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, CompressedSamples Z Y n h ((c+ε)*n) := by
  filter_upwards [limit_sample hz hy hY cost hp ep] with n a
  refine physical_sample hz hy hZ hY hp ?_ a.1 a.2
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem mesh_iff (k₀ : ℕ) {c : ℝ} (cp : 0 ≤ c) :
    MeshAt Z Y k₀ c ↔ fcLimit (reverseRows Z) (reverseRows Y) {1} ≤ c := by
  refine ⟨mesh_bound hz hy hZ hY cp,?_⟩
  intro cost k _ kt ε ep M _
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact ((eventually_ge_atTop M).and
    (mesh_tail hz hy hZ hY cost (h := 1/k) (by positivity) ep)).exists

end AnchorLift
#print axioms AnchorLift.physical_sample
#print axioms AnchorLift.mesh_tail
#print axioms AnchorLift.mesh_iff
