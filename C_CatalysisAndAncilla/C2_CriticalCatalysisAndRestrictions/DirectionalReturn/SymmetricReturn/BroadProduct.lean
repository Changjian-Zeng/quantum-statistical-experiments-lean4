import SymmetricReturn.BroadIntegral

noncomputable section
namespace SymmetricReturn
open AuxiliaryRadius MeasureTheory Real Filter Topology Set
set_option maxHeartbeats 1200000

variable {u v w A B K R : ℝ}

theorem curve_product (hu : 0 < u) (hw : 0 < w) (x y : ℝ) :
    curve u (x-y) * curve w y =
      curve (u+w) x * curve (u*w/(u+w)) (y - w*x/(u+w)) := by
  unfold curve
  rw [← exp_add, ← exp_add, log_div (by positivity) (by positivity), log_mul hu.ne' hw.ne']
  congr 1
  have hp : 0 < u+w := by positivity
  field_simp
  ring

theorem curve_product_integrable (hu : 0 < u) (hw : 0 < w) (x : ℝ) :
    Integrable (fun y => curve u (x-y) * curve w y) := by
  simp_rw [curve_product hu hw]
  exact ((curve_integrable_real (show 0 < u*w/(u+w) by positivity)).comp_sub_right _).const_mul _

theorem curve_product_integral (hu : 0 < u) (hw : 0 < w) (x A : ℝ) :
    (∫ y in Icc (-A) A, curve u (x-y) * curve w y) =
      curve (u+w) x * ∫ y in Icc (-A) A, curve (u*w/(u+w)) (y - w*x/(u+w)) := by
  simp_rw [curve_product hu hw]
  rw [integral_const_mul]

theorem broad_width (hu : 0 < u) (hv : u < v) (hb : 0 < B) :
    ∃ w : ℝ, 0 < w ∧ ∀ x, curve (u+w) x ≤ exp (B/2) * curve (v+w) x := by
  have vp := hu.trans hv
  let w := v/B
  have hw : 0 < w := by unfold w; positivity
  refine ⟨w,hw,fun x => ?_⟩
  have hu' : 0 < u+w := by positivity
  have hv' : 0 < v+w := by positivity
  have hlog : log (v+w) - log (u+w) ≤ B := by
    rw [← log_div hv'.ne' hu'.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hu']
    have he : B * w = v := by unfold w; field_simp
    nlinarith [mul_pos hb hu]
  have hquad : x^2 / (2*(v+w)) ≤ x^2 / (2*(u+w)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [curve,curve,← exp_add,exp_le_exp]
  linarith

theorem broad_cutoff (hu : 0 < u) (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ √(2*π) < exp (B/2) * (∫ y in Icc (-R) R, curve u y) := by
  have h : √(2*π) < exp (B/2) * √(2*π) :=
    lt_mul_of_one_lt_left (by positivity) (Real.one_lt_exp_iff.mpr (by positivity))
  exact ((eventually_gt_atTop (0:ℝ)).and
    (((curve_interval_limit hu).const_mul (exp (B/2))).eventually (lt_mem_nhds h))).exists

theorem broad_interval (hv : 0 < v) (hw : 0 < w) (hr : 0 < R) (hk : 0 ≤ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, |x| ≤ A + K → |w*x/(v+w)| + R ≤ A := by
  let A := (w*K + (v+w)*R)/v
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,fun x hx => ?_⟩
  have he : A * v = w*K + (v+w)*R := div_mul_cancel₀ _ hv.ne'
  rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (add_pos hv hw), ← le_sub_iff_add_le,
    div_le_iff₀ (add_pos hv hw)]
  nlinarith [mul_le_mul_of_nonneg_left hx hw.le]

end SymmetricReturn
