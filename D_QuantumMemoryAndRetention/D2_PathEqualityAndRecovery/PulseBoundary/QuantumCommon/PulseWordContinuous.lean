import QuantumCommon.PulseWordAnalytic

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℝ → Matrix ι ι ℂ}

private theorem sum_continuous {α : Type} [Fintype α] {f : α → ℝ → ℂ}
    (h : ∀ i, ContinuousAt (f i) 0) : ContinuousAt (fun a => ∑ i, f i a) 0 := by
  classical
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem pulse_word_continuous (hw : ∀ i j, ContinuousAt (fun t => W t i j) 0)
    (w : List (ℝ × Bool)) (i j : ι) :
    ContinuousAt (fun a => pulseWord W (pulseScale w a) i j) 0 := by
  induction w generalizing i j with
  | nil => exact continuousAt_const
  | cons p w ih =>
    obtain ⟨t,b⟩ := p
    have ht : ContinuousAt (fun a : ℝ => a*t) 0 := continuousAt_id.mul continuousAt_const
    have he (r s : ι) : ContinuousAt (fun a : ℝ => W (a*t) r s) 0 :=
      (hw r s).comp_of_eq ht (zero_mul t)
    change ContinuousAt (fun a => ((if b then (W (a*t))ᴴ else W (a*t)) *
      pulseWord W (pulseScale w a)) i j) 0
    simp only [Matrix.mul_apply]
    apply sum_continuous
    intro k
    have ha : ContinuousAt (fun a : ℝ => (if b then (W (a*t))ᴴ else W (a*t)) i k) 0 := by
      cases b
      · exact he i k
      · exact (he k i).star
    exact ha.mul (ih k j)

theorem pulse_word_near (hw : ∀ i j, ContinuousAt (fun t => W t i j) 0)
    (hw₀ : W 0 = 1) {ω : Matrix ι ι ℂ} (hω : trace ω = 1)
    (w : List (ℝ × Bool)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), trace (ω * pulseWord W (pulseScale w a)) ≠ 0 := by
  have hc : ContinuousAt (fun a => trace (ω * pulseWord W (pulseScale w a))) 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply sum_continuous
    intro i
    apply sum_continuous
    intro j
    exact continuousAt_const.mul (pulse_word_continuous hw w j i)
  have he : pulseWord W (pulseScale w 0) = 1 := by
    clear hc
    induction w with
    | nil => rfl
    | cons p w ih =>
      obtain ⟨t,b⟩ := p
      change (if b then (W (0*t))ᴴ else W (0*t)) * pulseWord W (pulseScale w 0) = 1
      simp [hw₀, ih]
  exact hc.eventually_ne (by simp [he,hω])

end QuantumCommon
