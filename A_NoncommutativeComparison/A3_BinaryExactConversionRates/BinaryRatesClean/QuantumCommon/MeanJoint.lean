import QuantumCommon.MeanExchange
import QuantumCommon.MeanFrameDistanceSharp

/-! A single numerical deficit at one realized block. It controls a
common approximate recovery and tests exact reversal, both with and
without a returned auxiliary. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 2100000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

omit [DecidableEq I] in
theorem mean_state_space {A : Sq I} (ha : IsQuantumState A) : Nonempty I := by
  by_contra h
  let _ : IsEmpty I := not_nonempty_iff.mp h
  have hz : A = 0 := by ext i; exact isEmptyElim i
  have htr := ha.2
  rw [hz,trace_zero] at htr
  exact zero_ne_one htr

theorem mean_block_state (hx : ∀ j, IsQuantumState (X j)) (n : ℕ) (j : τ) :
    IsQuantumState (tensorPowerMat (X j) n) :=
  ⟨tensorPowerMat_posSemidef (hx j).1 n,by rw [tensorPowerMat_trace,(hx j).2,one_pow]⟩

variable [Fintype τ]

theorem mean_joint_recovery (i : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k, supportedIn (X k) (X i)) (hm : 0 < m) (h : plainBlocks X Y n m) :
    let A := fun j => tensorPowerMat (X j) n
    let B := fun j => tensorPowerMat (Y j) m
    let δ := meanMoment A - meanMoment B
    0 ≤ δ ∧
    (∃ U, 4 * frameDistanceLoss (mean_block_state hx n) (mean_block_state hy m) U ≤
      (Fintype.card τ : ℝ) * δ) ∧
    (δ = 0 ↔ plainBlocks Y X m n) ∧
    (δ = 0 ↔ witnessBlocks i Y X m n) ∧
    (δ = 0 ↔ ∀ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), (n:ℝ)/m ≤ z) ∧
    (0 < δ ↔ ∃ z ∈ upperBounds (eventualRates (witnessBlocks i Y X)), z < (n:ℝ)/m) := by
  intro A B δ
  let _ := mean_state_space (mean_block_state hx n i)
  have ha : ∀ j, (A j).PosSemidef := fun j => (mean_block_state hx n j).1
  have hb : ∀ j, (B j).PosSemidef := fun j => (mean_block_state hy m j).1
  have h' : Exact A B := h
  have hn : 0 ≤ δ := sub_nonneg.mpr (mean_moment_full ha hb h').1
  have ez : δ = 0 ↔ plainBlocks Y X m n :=
    sub_eq_zero.trans (mean_moment_reversible ha hb h').symm
  have er := ez.trans (mean_attained_plain i hx hy hs hm h)
  obtain ⟨U,hu⟩ := mean_test_restore ha hb h'
  refine ⟨hn,⟨U,?_⟩,ez,ez.trans (mean_attained_cancel i hx hy hs hm h).symm,er,?_⟩
  · have ht : (∑ j, A j).trace.re = (Fintype.card τ : ℝ) := by
      have he : ∀ j, (A j).trace = 1 := fun j => (mean_block_state hx n j).2
      rw [trace_sum]
      simp [he]
    rw [← ht]
    exact frameDistanceLoss_le (mean_block_state hx n) (mean_block_state hy m) U hu
  · rw [lt_iff_le_and_ne,and_iff_right hn,ne_eq,eq_comm,er]
    push Not
    rfl

end QuantumCommon