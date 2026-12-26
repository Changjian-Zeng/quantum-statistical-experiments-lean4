import VerticalIntegrand

noncomputable section
namespace AiryEquation
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1300000

def envelope (a C M t : ℝ) :=
  exp C * exp (-a * t^2) * ((M^2 + M + t^2) + 2*M*|t| + (M + |t|) + 1)

theorem envelope_integrable {a : ℝ} (ha : 0 < a) (C M : ℝ) :
    Integrable (envelope a C M) := by
  have i := integrable_exp_neg_mul_sq ha
  have l := (integrable_mul_exp_neg_mul_sq ha).norm
  have q : Integrable (fun t : ℝ => t^2 * exp (-a * t^2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq ha (s := (2:ℝ)) (by norm_num)
  have j := (((i.const_mul (M^2+2*M+1)).add q).add (l.const_mul (2*M+1))).const_mul (exp C)
  refine j.congr (Eventually.of_forall fun t => ?_)
  simp only [envelope, Pi.add_apply, Real.norm_eq_abs, abs_mul,abs_of_pos (exp_pos _)]
  ring

theorem amp_bound {r x a C : ℝ} (ar : a ≤ r) (hc : height r x ≤ C) (t : ℝ) :
    |amp r x t| ≤ exp C * exp (-a * t^2) := by
  rw [amp,abs_of_pos (exp_pos _),← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ar (sq_nonneg t)]

theorem im_bound {r x a C M : ℝ} (ar : a ≤ r) (hc : height r x ≤ C)
    (hm : 0 ≤ M) (t : ℝ) : |re r x t| ≤ envelope a C M t ∧
    |im r x t| ≤ envelope a C M t := by
  have bound (v : ℝ) (hv : |v| ≤ 1) : |amp r x t * v| ≤ envelope a C M t := by
    rw [abs_mul]
    exact mul_le_mul (amp_bound ar hc t) (hv.trans (by
      linarith [sq_nonneg t,sq_nonneg M,abs_nonneg t,mul_nonneg hm (abs_nonneg t)] :
        1 ≤ (M^2 + M + t^2) + 2*M*|t| + (M + |t|) + 1)) (abs_nonneg _) (by positivity)
  exact ⟨bound _ (abs_cos_le_one _),bound _ (abs_sin_le_one _)⟩

theorem dx_bound {r x a C M : ℝ} (ar : a ≤ r) (hc : height r x ≤ C)
    (hr : |r| ≤ M) (t : ℝ) : |dx r x t| ≤ envelope a C M t := by
  have hm := (abs_nonneg r).trans hr
  rw [dx,abs_mul]
  apply mul_le_mul (amp_bound ar hc t) _ (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul]
  have h1 := mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one (phase r x t))
  have h2 := mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one (phase r x t))
  linarith [sq_nonneg M,sq_nonneg t, mul_nonneg hm (abs_nonneg t)]

theorem term_bound {r x z a C M : ℝ} (ar : a ≤ r) (hc : height r x ≤ C)
    (hr : |r| ≤ M) (hz : |z| ≤ M) (t : ℝ) : |term r x z t| ≤ envelope a C M t := by
  have hm := (abs_nonneg r).trans hr
  have hs : |r^2-z-t^2| ≤ M^2 + M + t^2 := by
    apply (abs_sub _ _).trans
    apply add_le_add
    · refine (abs_sub _ _).trans (add_le_add ?_ hz)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    · exact le_of_eq (abs_of_nonneg (sq_nonneg _))
  have ht : |2*r*t| ≤ 2*M*|t| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  rw [term,abs_mul]
  apply mul_le_mul (amp_bound ar hc t) _ (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (2*r*t)]
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one (phase r x t))).trans hs
  have h2 := (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one (phase r x t))).trans ht
  linarith [abs_nonneg t]

theorem both_int {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable (re r x) ∧ Integrable (im r x) := by
  have major := envelope_integrable hr (height r x) 0
  have h := im_bound (x := x) (r := r) le_rfl le_rfl (le_refl 0)
  have c : Continuous (re r x) := by unfold re amp phase; fun_prop
  have d : Continuous (im r x) := by unfold im amp phase; fun_prop
  exact ⟨major.mono' c.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact (h t).1),
    major.mono' d.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact (h t).2)⟩

end AiryEquation
