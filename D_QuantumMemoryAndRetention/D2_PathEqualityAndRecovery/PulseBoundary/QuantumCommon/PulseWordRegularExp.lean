import QuantumCommon.PulseWordRegular
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {Λ : Set ℂ}

theorem pulse_regular_norm (hH : star H = H) :
    ∃ M : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Icc 0 1, ‖exp (z • H)‖ ≤ M := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hc : Continuous (fun t : ℝ => exp (((t:ℂ) + t) • H)) := by
    exact (NormedSpace.exp_continuous).comp
      ((Complex.continuous_ofReal.add Complex.continuous_ofReal).smul continuous_const)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨M+1,?_⟩
  intro z hz
  have hr : ‖exp (z • H)‖ * ‖exp (z • H)‖ ≤ M := by
    rw [← CStarRing.norm_star_mul_self, star_exp,star_smul,hH,
      ← exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _),← add_smul,
      show star z + z = (z.re:ℂ) + z.re by apply Complex.ext <;> simp]
    exact hM z.re hz
  nlinarith [sq_nonneg (‖exp (z • H)‖-1)]

theorem pulseRegular.exp (hH : star H = H) :
    pulseRegular Λ (fun z : ℂ => NormedSpace.exp (z • H)) := by
  let E := fun i j : ι => (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have ha (i j : ι) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => NormedSpace.exp (w • H) i j) z := by
    have hl : AnalyticAt ℂ (fun w : ℂ => w • H) z := analyticAt_id.smul analyticAt_const
    have ht : AnalyticAt ℂ (fun w : ℂ => NormedSpace.exp (w • H)) z :=
      (exp_analytic (𝕂 := ℂ) _).comp hl
    exact ((E i j).analyticAt _).comp ht
  obtain ⟨M,hM⟩ := pulse_regular_norm hH
  refine ⟨fun i j z _ => ha i j z, fun i j z _ => (ha i j z).continuousAt.continuousWithinAt,
    (∑ i, ∑ j, ‖E i j‖)*M,?_⟩
  intro z hz i j
  have hE : ‖E i j‖ ≤ ∑ i, ∑ j, ‖E i j‖ :=
    (Finset.single_le_sum (f := fun l => ‖E i l‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r => ∑ l, ‖E r l‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i))
  exact ((E i j).le_opNorm (NormedSpace.exp (z • H))).trans
    (mul_le_mul hE (hM z hz) (norm_nonneg _) ((norm_nonneg _).trans hE))

end QuantumCommon
