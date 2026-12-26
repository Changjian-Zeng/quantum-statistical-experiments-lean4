import QuantumCommon.Reuse
import QuantumCommon.BlockRate
import Base

/-! Reusing the same auxiliary removes any fixed positive loss
in a comparison of powers. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory

theorem indexOrder_strip {a b c d : ℝ} {n m : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (h : ∀ k : ℕ, a^(n*k) * c ≤ b^(m*k) * d) : a^n ≤ b^m := by
  simp only [pow_mul] at h
  by_contra! he
  have hp : 0 < a^n := lt_of_le_of_ne (pow_nonneg ha n) fun hz =>
    he.not_ge (hz ▸ pow_nonneg hb m)
  have hq : 0 < b^m := by
    by_contra! hn
    have hf := h 1
    rw [pow_one,pow_one] at hf
    exact (mul_pos hp hc).not_ge (hf.trans (mul_nonpos_of_nonpos_of_nonneg hn hd))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (d/c) ((one_lt_div hq).mpr he)
  rw [div_pow,div_lt_div_iff₀ hc (pow_pos hq k),mul_comm d] at hk
  exact hk.not_ge (h k)

theorem indexOrder_repeat {τ I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {n m : ℕ} (h : fixedBlocks X Y D n m) (k : ℕ) :
    fixedBlocks X Y D (n*k) (m*k) :=
  repeat_block (fixed_stable X Y D (fun i => (hx i).2) (fun i => (hy i).2)) h k

end QuantumCommon
