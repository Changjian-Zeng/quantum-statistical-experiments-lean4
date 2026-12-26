import QuantumCommon.Discard
import QuantumCommon.Join
import QuantumCommon.BlockRate
import QuantumCommon.Matched
import QuantumCommon.Applications

/-! A finite exact conversion uses the same row index in all tensor factors.
No additional closure hypotheses are needed for the ordinary rate. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)

def plainBlocks (n m : ℕ) : Prop :=
  Exact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m)

theorem discard_power (hy : ∀ i, (Y i).trace = 1) {k m : ℕ} (h : k ≤ m) :
    plainBlocks Y Y m k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨Φ,hΦ⟩ := exact_drop (fun i => tensorPowerMat (Y i) k)
    (fun i => tensorPowerMat (Y i) l) (fun i => by rw [tensorPowerMat_trace,hy,one_pow])
  refine ⟨relabel (splitWord ο k l) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_split, relabel_apply,hΦ i]
  rfl

theorem plain_stable (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    BlockStable (plainBlocks X Y) where
  empty := exact_empty X Y hx
  add := fun h g => exact_add h g
  down := fun h le => exact_trans h (discard_power Y hy le)

theorem plain_upper_eq (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    upperBounds (blockSlopes (plainBlocks X Y)) = upperBounds (eventualRates (plainBlocks X Y)) :=
  block_upper_eq (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))

theorem plain_limit_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (a : ℝ) : IsLUB (blockSlopes (plainBlocks X Y)) a ↔
      0 ≤ a ∧ (∀ r : ℝ, 0 ≤ r → r < a → EventuallyFloor (plainBlocks X Y) r) ∧
      (∀ r : ℝ, a < r → ¬ EventuallyFloor (plainBlocks X Y) r) :=
  block_limit_iff (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))

/-- Directly relates the native types of the two previous libraries. -/
theorem ordinary_rate_transport {h a b : ℕ} (P : ZeroInterDuality.Experiment h a)
    (Q : ZeroInterDuality.Experiment h b)
    (hp : ZeroInterDuality.IsValidExperiment P) (hq : ZeroInterDuality.IsValidExperiment Q) :
    upperBounds (blockSlopes (fun n m => ZeroInterDuality.ExactConvertible
      (ZeroInterDuality.expTensorPow P n) (ZeroInterDuality.expTensorPow Q m))) =
    upperBounds (eventualRates (fun n m => CatalystCenterPetz.ExactConvertible
      (CatalystCenterPetz.expTensorPow P n) (CatalystCenterPetz.expTensorPow Q m))) := by
  simp only [zero_block_iff,center_block_iff]
  exact plain_upper_eq P Q ((zero_valid_iff P).mp hp) ((zero_valid_iff Q).mp hq)

end QuantumCommon
