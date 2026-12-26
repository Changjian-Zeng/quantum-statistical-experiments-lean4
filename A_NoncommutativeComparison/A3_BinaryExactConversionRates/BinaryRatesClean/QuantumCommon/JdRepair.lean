import QuantumCommon.JdRepairCore
import QuantumCommon.JdRepairRead

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y S : Fin 2 → Sq G}
  {R : Fin 2 → Sq U} {p : Fin 2 → ℝ} {L a : ℝ} {n j : ℕ}

/-- Measure the last j copies and repair the given instrument on the first n. -/
theorem jdRepair_rows (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ i, IsQuantumState (R i)) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • Y i))
    (hg : Exact (fcBlock X n)
      (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i)))
    (h : Exact X (ternary (p 0) (p 1)))
    (hj : ∀ i, 0 ≤ p i ^ j ∧ p i ^ j ≤ 1 / (1+L)) :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      Exact (fcBlock X (n+j)) (fun i => fromBlocks ((q i : ℂ) • Y i) 0 0
        (((1-q i : ℝ) : ℂ) • R i)) := by
  obtain ⟨q,hq,g⟩ := jdRepair_core (p := fun i => p i ^ j)
    (fcBlock_state hx n) hy hr hL hS hg hj
  exact ⟨q,hq,exact_trans (jdRepair_read (p := p) hx h n j) g⟩

/-- The common exponential cost is independent of the chosen block. -/
theorem jdRepair (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ i, IsQuantumState (R i)) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • Y i))
    (hg : Exact (fcBlock X n)
      (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i)))
    (ha : 0 ≤ a) (h : Exact X (ternary (exp (-a)) (exp (-a))))
    (hj : exp (-((j:ℝ)*a)) ≤ 1/(1+L)) :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      Exact (fcBlock X (n+j)) (fun i => fromBlocks ((q i : ℂ) • Y i) 0 0
        (((1-q i : ℝ) : ℂ) • R i)) := by
  have hb : exp (-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩
  rw [← mul_neg, exp_nat_mul] at hj
  exact jdRepair_rows (p := fun _ => exp (-a)) hx hy hr hL hS hg h
    (fun _ => ⟨pow_nonneg hb.1 j,hj⟩)

theorem jdRepair_threshold (hL : 0 ≤ L) (ha : 0 < a) (hj : log (1+L) / a ≤ (j:ℝ)) :
    exp (-((j:ℝ)*a)) ≤ 1/(1+L) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (show 0 < 1+L by positivity) (by
    simpa only [exp_log (show 0 < 1+L by positivity)] using
      exp_le_exp.mpr ((div_le_iff₀ ha).mp hj))

end QuantumCommon
