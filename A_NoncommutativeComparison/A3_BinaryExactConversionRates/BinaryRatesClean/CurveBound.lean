import SlopeTail
import LogCurvature

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open Filter Topology

theorem curve_bound {C C₁ C₂ B : ℝ → ℝ} {β d U : ℝ}
    (p : ∀ t ∈ Set.Ici (0:ℝ), 0 < C t)
    (h : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt C (C₁ t) t)
    (e : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt C₁ (C₂ t) t)
    (q : ∀ t ∈ Set.Ioi (0:ℝ), C t * C₂ t ≤ C₁ t ^ 2)
    (dp : 0 < d) (lo : ∀ t : ℝ, 0 ≤ t → d ≤ exp (β*t) * C t)
    (up : ∀ t : ℝ, 0 ≤ t → exp (β*t) * C t ≤ B t)
    (bh : Tendsto B atTop (𝓝 U)) : C 0 ≤ U := by
  have low : ∃ b : ℝ, ∀ᶠ t in atTop, b ≤ log (C t) + β*t := by
    refine ⟨log d, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    have a := log_le_log dp (lo t ht)
    rw [log_mul (exp_pos _).ne' (p t ht).ne', log_exp, add_comm] at a
    exact a
  apply ge_of_tendsto bh
  filter_upwards [eventually_ge_atTop 0] with t ht
  have a := slope_origin (log_curvature β p h e q) low ht
  simp only [mul_zero,add_zero] at a
  have l := exp_le_exp.mpr a
  rw [exp_log (p 0 (Set.mem_Ici.mpr le_rfl)), Real.exp_add, exp_log (p t ht), mul_comm] at l
  exact l.trans (up t ht)

end CircleLimits
#print axioms CircleLimits.curve_bound
