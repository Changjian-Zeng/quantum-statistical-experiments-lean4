import QuantumCommon.PulseWord
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace QuantumCommon
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ℝ → Matrix ι ι ℂ}

def pulseScale (w : List (ℝ × Bool)) (a : ℝ) : List (ℝ × Bool) :=
  w.map (fun z => (a*z.1,z.2))

private theorem analytic_sum {α : Type} [Fintype α] {f : α → ℝ → ℂ} {x : ℝ}
    (h : ∀ i, AnalyticAt ℝ (f i) x) : AnalyticAt ℝ (fun a => ∑ i, f i a) x := by
  simpa only [← Finset.sum_apply] using
    Finset.analyticAt_sum (f := f) Finset.univ (fun i _ => h i)

theorem pulse_word_entry
    (hx : ∀ i j, AnalyticOnNhd ℝ (fun t => X t i j) Set.univ)
    (w : List (ℝ × Bool)) (i j : ι) (x : ℝ) :
    AnalyticAt ℝ (fun a => pulseWord X (pulseScale w a) i j) x := by
  induction w generalizing i j with
  | nil => exact analyticAt_const
  | cons p w ih =>
    obtain ⟨t,b⟩ := p
    have ht : AnalyticAt ℝ (fun a : ℝ => a*t) x :=
      analyticAt_id.mul (analyticAt_const (v := t))
    have he (r s : ι) : AnalyticAt ℝ (fun a : ℝ => X (a*t) r s) x :=
      (hx r s (x*t) (Set.mem_univ _)).comp (f := fun a => a*t) ht
    change AnalyticAt ℝ (fun a => ((if b then (X (a*t))ᴴ else X (a*t)) *
      pulseWord X (pulseScale w a)) i j) x
    simp only [Matrix.mul_apply]
    apply analytic_sum
    intro k
    have ha : AnalyticAt ℝ (fun a : ℝ => (if b then (X (a*t))ᴴ else X (a*t)) i k) x := by
      cases b
      · exact he i k
      · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (he k i)
    exact ha.mul (ih k j)

theorem pulse_word_analytic
    (hx : ∀ i j, AnalyticOnNhd ℝ (fun t => X t i j) Set.univ)
    (ρ : Matrix ι ι ℂ) (w : List (ℝ × Bool)) :
    AnalyticOnNhd ℝ (fun a => trace (ρ * pulseWord X (pulseScale w a))) Set.univ := by
  intro x _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply analytic_sum
  intro i
  apply analytic_sum
  intro j
  exact (analyticAt_const (v := ρ i j)).mul (pulse_word_entry hx w j i x)

end QuantumCommon
