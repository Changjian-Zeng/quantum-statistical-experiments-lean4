import QuantumCommon.FixedMass
import QuantumCommon.HarmonicExamples
import QuantumCommon.BetterAnchor

namespace QuantumCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open QCert Filter
open scoped Topology

theorem mixed_mass_law : MassLaw ((255:ℝ)/256*(65535/65536)) (1241/10000) 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, anchor_mass, sharp_right_trace⟩

theorem mixed_strict_gap : StrictGap 531 :=
  strict_gap_of_power mixed_mass_law (by decide) anchor_power

theorem midpoint_mass_law : MassLaw betterP (1241/10000) 2 :=
  ⟨betterP_pos, betterP_lt_one, by norm_num, by norm_num, by norm_num,
    anchor_mass_of betterZ_psd betterZ_trace betterP_pos better_leftR better_leftS,
    sharp_right_trace⟩

theorem midpoint_strict_gap : StrictGap 532 :=
  strict_gap_of_power midpoint_mass_law (by decide) better_power

/-- A single pair of experiments and a single numerical obstruction for
exact outputs and the indicated one-sided error schedules. -/
theorem midpoint_operational_gap :
    let F := plainBlocks gapSource gapTarget
    let R := sSup (blockSlopes F)
    Tendsto (QRate.best F) atTop (nhds R) ∧
    sSup (eventualRates F) = R ∧
    R ≤ traceSlope betterP (1241/10000) ∧
    traceSlope betterP (1241/10000) < 1/532 ∧
    (1:ℝ) ≤ sInf (rates34 leftR leftS rightR rightS) ∧
    (1:ℝ) ≤ ⨅ t, orderRatio t ∧
    (∀ n m : ℕ, 0 < n → F n m → 532*m < n) ∧
    (∀ lam : ℝ, traceSlope betterP (1241/10000) * decay < lam →
      limsup (QRate.best (imperfectKraus (fun n => Real.exp (-lam*n)))) atTop ≤
        traceSlope betterP (1241/10000)) := by
  refine ⟨gap_best_tendsto, gap_rate_forms.1, mass_rate midpoint_mass_law,
    slope_lt_inv midpoint_mass_law (by decide : 0 < 532) better_power,
    value34, order_lower, midpoint_strict_gap.1, ?_⟩
  intro lam hl
  have eq : imperfectKraus (fun n => Real.exp (-lam*n)) =
      imperfect (fun n => Real.exp (-lam*n)) := by
    funext n m
    exact propext (imperfect_iff_kraus _ _ _).symm
  rw [eq]
  exact mass_approx_rate midpoint_mass_law hl

end QuantumCommon
