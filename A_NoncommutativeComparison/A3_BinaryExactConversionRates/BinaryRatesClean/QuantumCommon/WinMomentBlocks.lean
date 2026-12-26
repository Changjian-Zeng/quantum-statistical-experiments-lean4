import QuantumCommon.WinMomentCost
import QuantumCommon.WinMomentPower

/-! Finite delivery at the actual scale of the witness. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K W p : ℕ} {c e : ℝ}

/-- The enlarged length works for every repetition count, with the same
    auxiliary returned as a product. The auxiliary may also be discarded. -/
theorem winMoment_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hp : (2:ℝ)^p < 16*c) (hk : K ≤ W) (hw : BinWitness X Y n m K (2^p*e)) :
    let q := binFailure X
    let start := binFlagCount 2 q + 3 * W^3 * binFlagCount (3/2) q
    let repair := binFlagCount c q + binFlagCount e q + 4 * binFlagCount 2 q
    ∀ k l : ℕ, start + (n+repair)*k ≤ l →
      Exact (fun i => tensorPowerMat (X i) l)
        (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ binPair (binLength K) i) ∧
      plainBlocks X Y l (m*k) := by
  intro q start repair k l hl
  have hq : 0 ≤ binFailure X := (binMiss_data (Z := X 1) (hx 0)).2.2.2.1
  have h₁ := winMoment_cubic hq hu hk
  have h₂ := winMoment_repair hq hu hc he hp
  have hlen := (Nat.add_le_add h₁ (Nat.mul_le_mul_right k (Nat.add_le_add_left h₂ n))).trans hl
  have h := binWitness_delivery hx hy hu hw
  have hi := exact_trans (discard_power X (fun i => (hx i).2) hlen) (h.keep k)
  exact ⟨hi, exact_trans hi (exact_drop _ _ (fun i => (binStart_states (binLength K) i).2))⟩

end QuantumCommon
