import OuterComparison.OuterGeometry
import Mathlib.Analysis.SpecificLimits.Normed

/-! The witnesses can use different output channels and auxiliaries at
each tolerance. Only the measured rows enter the closed comparison. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I J τ : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {Q : Sq J} {C : τ → Sq I} {Y : τ → Sq J}

theorem outer_closed_transfer (hy : ∀ i, IsQuantumState (Y i)) {S : Set (τ → Sq J)}
    (hs : IsClosed S)
    (near : ∀ ε : ℝ, 0 < ε → ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)),
      (∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 < ε) ∧ Z ∈ S) : Y ∈ S := by
  choose Z hz h using fun n : ℕ => near (1 / ((n : ℝ) + 1)) (by positivity)
  have lim : Tendsto Z atTop (𝓝 Y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have upper : Tendsto (fun n : ℕ => 2 * ‖(1 : Sq J)‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖(1 : Sq J)‖))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) upper
    exact (outer_distance_norm (hz n i) (hy i)).trans
      (mul_le_mul_of_nonneg_left ((h n).1 i).le (by positivity))
  exact hs.mem_of_tendsto lim (Eventually.of_forall fun n => (h n).2)

theorem outer_order_limit (hy : ∀ i, IsQuantumState (Y i))
    (near : ∀ ε : ℝ, 0 < ε → ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)),
      (∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 < ε) ∧
      (∀ i, (Q * Z i * Q).trace.re ≤ (C i).trace.re) ∧
      (∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef →
        (c • (Q * Z j * Q) - Q * Z i * Q).PosSemidef)) :
    (∀ i, (Q * Y i * Q).trace.re ≤ (C i).trace.re) ∧
    (∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef →
      (c • (Q * Y j * Q) - Q * Y i * Q).PosSemidef) := by
  let S := {Z : τ → Sq J |
    (∀ i, (Q * Z i * Q).trace.re ≤ (C i).trace.re) ∧
    (∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef →
      (c • (Q * Z j * Q) - Q * Z i * Q).PosSemidef)}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and, Set.ofPred_forall, ← Matrix.nonneg_iff_posSemidef]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le ?_ continuous_const)
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun c =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const ?_)
    all_goals fun_prop
  exact outer_closed_transfer hy hs near

end QuantumCommon
