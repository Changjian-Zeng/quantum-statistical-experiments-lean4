import QuantumCommon.Reuse

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open BlockDiagMemory
open scoped Kronecker
set_option maxHeartbeats 850000

variable {I G L T : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype L] [DecidableEq L]
  {X : T → Matrix I I ℂ} {Y : T → Matrix G G ℂ} {C : T → Matrix L L ℂ}
  {p n m : ℕ}

/-- Prepare once and return the full product with the same auxiliary on every block. -/
theorem binRepeat_keep (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (init : Exact (fun i => tensorPowerMat (X i) p) C)
    (step : fixedBlocks X Y C n m) (k : ℕ) :
    Exact (fun i => tensorPowerMat (X i) (p+n*k))
      (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ C i) := by
  rw [Nat.add_comm]
  have h := repeat_block (fixed_stable X Y C hx hy) step k
  obtain ⟨Φ,hΦ⟩ := exact_trans (exact_kron (exact_id (fun i => tensorPowerMat (X i) (n*k))) init) h
  refine ⟨relabel (splitWord I (n*k) p) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_split, relabel_apply, hΦ i]
  rfl

theorem binRepeat_fill (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (hc : ∀ i, (C i).trace = 1)
    (init : Exact (fun i => tensorPowerMat (X i) p) C)
    (step : fixedBlocks X Y C n m) (k l : ℕ) (hl : p+n*k ≤ l) :
    plainBlocks X Y l (m*k) := by
  apply exact_trans (discard_power X hx hl)
  exact exact_trans (binRepeat_keep hx hy init step k) (exact_drop _ C hc)

theorem binRepeat_all (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (hc : ∀ i, (C i).trace = 1)
    (init : Exact (fun i => tensorPowerMat (X i) p) C)
    (step : fixedBlocks X Y C n m) (l : ℕ) :
    plainBlocks X Y l (m*((l-p)/n)) := by
  by_cases hl : p ≤ l
  · apply binRepeat_fill hx hy hc init step
    have h := Nat.mul_div_le (l-p) n
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hl), Nat.zero_div, mul_zero]
    exact (plain_stable X Y hx hy).empty _

theorem binRepeat_eventual (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (hc : ∀ i, (C i).trace = 1)
    (init : Exact (fun i => tensorPowerMat (X i) p) C)
    (step : fixedBlocks X Y C n m) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < (m:ℝ)/n) : EventuallyFloor (plainBlocks X Y) r := by
  have hd : 0 < (m:ℝ) - r*n := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hlt)
  obtain ⟨k,hk⟩ := exists_nat_gt (r*p / ((m:ℝ) - r*n))
  have hpos : 0 < k := by
    have : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  exact eventual_of_better_block (plain_stable X Y hx hy) (n := p+n*k) (by positivity)
    (binRepeat_fill hx hy hc init step k _ le_rfl) hr (by
      rw [lt_div_iff₀ (by positivity)]
      push_cast
      linarith only [(div_lt_iff₀ hd).mp hk])

end QuantumCommon
