import SinglePinMesh

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open scoped ENNReal Classical
open CatalystCenterPetz (asymptoticRateOf)

def gridValue (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (k₀ : ℕ) : ℝ≥0∞ :=
  sInf {x | ∃ (k : ℕ) (_ : k₀ ≤ k) (hk : 2 ≤ k) (z : ℝ × ℝ),
    z ∈ gridPairs hz hy u v hk ∧ z.2 < 0 ∧ x = ENNReal.ofReal (z.1/z.2)}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
include hz hy hZ hY


omit hZ hY in
theorem pin_exact_limit (e : Exact Z Y) : fcLimit Z Y {0} = 0 := by
  have a : FcAt Z Y {0} 0 := (fcZero hz hy).mpr e
  have b := fcLimit_le hz hy ⟨_,a⟩ Nat.one_pos (fcAt_power hz hy a 1)
  exact le_antisymm (by simpa using b) (fcLimit_spec hz hy ⟨_,a⟩).2.1

theorem pin_block_necessary (k₀ : ℕ) (h : plainBlocks Z Y a b) : GridBlock hz hy u v k₀ a b :=
  (single_pin_block hz hy hZ hY u v k₀ a b).mp
    (pin_exact_limit (fcBlock_state hz a) (fcBlock_state hy b) h)

theorem pin_zero_bound (k₀ : ℕ) : GridBound hz hy u v k₀ 0 := by
  have stable := plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)
  intro k ge hk z p
  simpa only [Nat.cast_one,Nat.cast_zero,one_mul] using
    pin_block_necessary hz hy hZ hY u v k₀ (stable.empty 1) k ge hk z p

theorem pin_value_iff (k₀ : ℕ) :
    ENNReal.ofReal r ≤ gridValue hz hy u v k₀ ↔ GridBound hz hy u v k₀ r := by
  constructor
  · intro h k ge hk z p
    have a := pin_zero_bound hz hy hZ hY u v k₀ k ge hk z p
    rw [zero_mul] at a
    rcases (single_pin_nonpos hz hy hY u v hk z p).eq_or_lt with g|g
    · rwa [g,mul_zero]
    have b : ENNReal.ofReal r ≤ ENNReal.ofReal (z.1/z.2) :=
      h.trans (sInf_le ⟨k,ge,hk,z,p,g,rfl⟩)
    exact (le_div_iff_of_neg g).mp
      ((ENNReal.ofReal_le_ofReal_iff (div_nonneg_of_nonpos a g.le)).mp b)
  · intro h
    apply le_sInf
    rintro _ ⟨k,ge,hk,z,p,g,rfl⟩
    exact ENNReal.ofReal_le_ofReal ((le_div_iff_of_neg g).mpr (h k ge hk z p))

theorem pin_value_upper (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) ≤ gridValue hz hy u v k₀ := by
  rw [rate_eq_blocks (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2))]
  apply sSup_le
  rintro _ ⟨_,⟨n,m,hn,h,rfl⟩,rfl⟩
  apply (pin_value_iff hz hy hZ hY u v k₀).mpr
  intro k ge hk z p
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm z.1]
  exact pin_block_necessary hz hy hZ hY u v k₀ h k ge hk z p


end PinnedRates
#print axioms PinnedRates.gridValue
#print axioms PinnedRates.pin_exact_limit
#print axioms PinnedRates.pin_block_necessary
#print axioms PinnedRates.pin_zero_bound
#print axioms PinnedRates.pin_value_iff
#print axioms PinnedRates.pin_value_upper