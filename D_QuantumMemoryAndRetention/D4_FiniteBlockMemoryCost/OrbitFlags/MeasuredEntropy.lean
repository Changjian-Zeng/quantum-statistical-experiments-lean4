import RotationGeometry

noncomputable section
namespace LieMemory
open Real MeasureTheory
variable {α : Type} [Fintype α]

def predMass (s : Set α) (P : α → ℝ) : ℝ :=
  ∑ i, s.indicator P i

def discrepancy (P Q : α → ℝ) : ℝ :=
  ∑ i, P i * log (P i / Q i)

theorem tilt_scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (dom : 0 < p → 0 < q)
    (t : ℝ) : t * p + p ≤ p * log (p / q) + q * exp t := by
  rcases hp.eq_or_lt with e | h
  · subst p
    simpa using mul_nonneg hq (exp_pos t).le
  have hq' := dom h
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (t - log (p / q))) hp
  rw [exp_sub,exp_log (div_pos h hq'),div_div_eq_mul_div,
      ← mul_div_assoc,mul_div_cancel_left₀ _ h.ne'] at b
  linarith

theorem tilt_finite {P Q : α → ℝ} (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (dom : ∀ i, 0 < P i → 0 < Q i) (p1 : ∑ i, P i = 1) (q1 : ∑ i, Q i = 1)
    (t : ℝ) (s : Set α) :
    t * predMass s P ≤ discrepancy P Q + exp t * predMass s Q := by
  have a (i : α) :
      t * s.indicator P i + P i ≤
        P i * log (P i / Q i) + exp t * s.indicator Q i + Q i := by
    by_cases h : i ∈ s
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      linarith [tilt_scalar (hp i) (hq i) (dom i) t,hq i]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]
    simpa using tilt_scalar (hp i) (hq i) (dom i) 0
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,p1,q1,add_le_add_iff_right] at b
  exact b

theorem tilt_tail {P Q : α → ℝ} (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (dom : ∀ i, 0 < P i → 0 < Q i) (p1 : ∑ i, P i = 1) (q1 : ∑ i, Q i = 1)
    {t : ℝ} {s : Set α} (tail : predMass s Q ≤ exp (-t)) :
    t * predMass s P ≤ discrepancy P Q + 1 := by
  refine (tilt_finite hp hq dom p1 q1 t s).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left tail (exp_pos t).le).trans_eq (by rw [← exp_add]; simp)

theorem integrated_tilt {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (bound : ∀ᵐ z ∂ν, t * (1 - f z) ≤ g z + 1)
    (avg : (∫ z, g z ∂ν) + 1 ≤ t / 16) :
    15 / 16 ≤ ∫ z, f z ∂ν := by
  have b := integral_mono_ae (((integrable_const 1).sub hf).const_mul t)
    (hg.add (integrable_const 1)) bound
  simp only [Pi.add_apply,Pi.sub_apply] at b
  rw [integral_const_mul,integral_sub (integrable_const _) hf,
    integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul] at b
  apply (mul_le_mul_iff_of_pos_left ht).mp
  linarith

end LieMemory
