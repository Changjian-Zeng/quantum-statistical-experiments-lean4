import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

namespace QuantumCommon
open Filter Set Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def indexCurve (w a : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (a i * s)

theorem indexCurve_pos [Nonempty ι] {w : ι → ℝ} (a : ι → ℝ)
    (hw : ∀ i, 0 < w i) (t : ℝ) : 0 < indexCurve w a t :=
  Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty

theorem indexCurve_log_analytic [Nonempty ι] {w : ι → ℝ} (a : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    AnalyticOnNhd ℝ (fun s => Real.log (indexCurve w a s)) univ := by
  intro t _
  have h : AnalyticAt ℝ (indexCurve w a) t := by
    unfold indexCurve
    fun_prop
  exact h.log (indexCurve_pos a hw t)

/-- Continuation concerns the exponential representation only. There is no
claim that the operational profile outside the unit interval is monotone. -/
theorem indexCurve_extend [Nonempty ι] [Nonempty κ] {w a : ι → ℝ} {v b : κ → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) {r : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.log (indexCurve w a t) = r * Real.log (indexCurve v b t)) :
    ∀ t : ℝ, Real.log (indexCurve w a t) = r * Real.log (indexCurve v b t) := by
  have ha := indexCurve_log_analytic a hw
  have hb : AnalyticOnNhd ℝ (fun t => r * Real.log (indexCurve v b t)) univ :=
    fun t ht => analyticAt_const.mul (indexCurve_log_analytic b hv t ht)
  exact congrFun (ha.eq_of_eventuallyEq hb (z₀ := (1/2:ℝ))
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2)
       (by norm_num : (1:ℝ)/2 < 1)) (fun t ht => h t (Ioo_subset_Icc_self ht))))

end QuantumCommon
