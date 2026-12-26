import SinglePinStack
import SinglePinSupply

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
include hz hy hZ hY


omit hY in
theorem pin_restore_sample (hk : 2 ≤ k) {t r : ℝ} {n : ℕ}
    (h : CompressedSamples Z Y n (1/k) t)
    (cap : ∀ e : ℕ, 0 < e → e ≤ (n+1)^(Fintype.card I ^ 2)*(n+1)^(Fintype.card G ^ 2) →
      t + Real.log e ≤ r) :
    ∃ Φ : CPTPMap (Fin n → u.F) (Fin n → v.F),
      Φ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
      ∀ i : Nodes k, Full Φ (tensorPowerMat (CFC.sqrt (u.form 1 i.val)) n)
        (tensorPowerMat (CFC.sqrt (v.form 1 i.val)) n) (weight k i) r := by
  obtain ⟨w,y,Ψ,e,g⟩ := h
  have ne := word_nonempty hz (base_meet hz hZ) w
  obtain ⟨E,fe,de,nE,K,card,_,dual⟩ := kraus_choice Ψ
  have c := cap (Fintype.card E) Fintype.card_pos (card.trans (Nat.mul_le_mul
    (w.size.trans (card_pairClass I n)) (y.size.trans (card_pairClass G n))))
  refine pin_restore hz hy u v w y hk Ψ e fun i => ?_
  exact (pin_stack_sample dual (w.form_pos ((word_exact Z n).2.2 hz) 1)
    (y.form_pos ((word_exact Y n).2.2 hy) 1) hk g i).mono c

theorem pin_upper_of_mesh (m : MeshAt Z Y k₀ r) (ge : k₀ ≤ k) (hk : 2 ≤ k) :
    r ∈ upperBounds (pinSlopes (nodes_open hk)
      (chartPacket u hz hk) (chartPacket v hy hk)) := by
  let _ := nodes_finite hk
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  apply (test_iff_powers (pin_system (nodes_open hk) (nodes_positive hk))
    (chart_mass u hz hZ hk) (chart_mass v hy hY hk)).mpr
  intro t lt
  obtain ⟨M,mp,cap⟩ := env_cutoff (t-r) (sub_pos.mpr lt) (Fintype.card I ^ 2)
    (Fintype.card G ^ 2) 1
  obtain ⟨n,hn,samp⟩ := m k ge hk ((t-r)/2) (half_pos (sub_pos.mpr lt)) M mp
  refine ⟨n,mp.trans hn,?_⟩
  apply (below_tensor (nodes_open hk) (chartPacket u hz hk)
    (chartPacket v hy hk) n n ((n:ℝ)*t)).mpr
  exact pin_restore_sample hz hy hZ u v hk samp
    (fun e ep le => by linarith only [cap n hn e ep le])

theorem single_pin_level (k₀ : ℕ) (hr : 0 ≤ r) :
    fcLimit Z Y {0} ≤ r ↔
      ∀ k, k₀ ≤ k → ∀ hk : 2 ≤ k,
        r ∈ upperBounds (pinSlopes (nodes_open hk)
          (chartPacket u hz hk) (chartPacket v hy hk)) := by
  constructor
  · intro h k ge hk
    rw [← reverse_limit] at h
    exact pin_upper_of_mesh hz hy hZ hY u v ((mesh_iff hz hy hZ hY k₀ hr).mpr h) ge hk
  · intro h
    exact plan_cost hz hy hZ hY hr (single_pin_plan hz hy hZ hY u v h)

theorem single_pin_cost (k₀ : ℕ) : fcLimit Z Y {0} = 0 ↔ GridBound hz hy u v k₀ 1 := by
  refine ⟨fun h k ge hk z p => ?_,single_pin_unit hz hy hZ hY u v⟩
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  have q := (single_pin_level hz hy hZ hY u v k₀ le_rfl).mp h.le k ge hk
  have e := (single_power_iff (Below (weight k)) (shift (weight k))
    (chart_mass u hz hZ hk) (chart_mass v hy hY hk) 1 1).mp
    (by rw [pow_one,pow_one]; exact q) z p
  rwa [Nat.cast_one, one_mul] at e

theorem single_pin_block (k₀ a b : ℕ) :
    fcLimit (fcBlock Z a) (fcBlock Y b) {0} = 0 ↔ GridBlock hz hy u v k₀ a b := by
  refine ⟨fun h k ge hk => ?_,single_pin_zero hz hy hZ hY u v⟩
  exact (grid_upper hz hy u v hZ hY hk a b).mp
    ((single_pin_level (fcBlock_state hz a) (fcBlock_state hy b) (tensor_range_mono hZ a)
      (tensor_range_mono hY b) (blockChart u a) (blockChart v b) k₀ le_rfl).mp h.le k ge hk)


end PinnedRates
#print axioms PinnedRates.pin_restore_sample
#print axioms PinnedRates.pin_upper_of_mesh
#print axioms PinnedRates.single_pin_level
#print axioms PinnedRates.single_pin_cost
#print axioms PinnedRates.single_pin_block