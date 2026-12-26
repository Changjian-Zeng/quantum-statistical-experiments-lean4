import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal Topology
variable {d : ℕ}

theorem LineData.weight_memLp (S : LineData d) : MemLp (circleData S.P) ∞ circleLaw := by
  have w := edge_weight S.hm S.ha S.hb S.lo S.up
  apply MemLp.of_bound w.measurable ‖max 1 (max S.b S.a⁻¹) • (1 : Space d)‖
  filter_upwards [w.pos,w.upper] with t hp hu
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hu hp.posSemidef.nonneg

def LineData.lpWeight (S : LineData d) : Lp (Space d) ∞ circleLaw :=
  S.weight_memLp.toLp _

theorem LineData.lpWeight_ae (S : LineData d) :
    ∀ᵐ t ∂circleLaw, S.lpWeight t = circleData S.P t :=
  S.weight_memLp.coeFn_toLp

theorem LineData.weight_operator_ae (S : LineData d) (v : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, circleMultiplier_transpose d S.lpWeight v t =
      onFiber (circleData S.P t)ᵀ (v t) := by
  filter_upwards [circleMultiplier_transpose_ae S.lpWeight v,S.lpWeight_ae] with t ht he
  rw [ht,he]

variable {α : ℝ}

theorem LineData.weight_inverse_bound (S : LineData d) (ha : 0 < α)
    (hs : ∀ u, α • (1 : Space d) ≤ S.P u) (u : ℝ) :
    ‖(S.P u)⁻¹‖ ≤ ‖α⁻¹ • (1 : Space d)‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (reciprocal_bounds ha S.hb (hs u) (S.up u)).2 (fiber_pos ha (hs u)).inv.posSemidef.nonneg

theorem weight_inverse_dist (S R : LineData d) (ha : 0 < α)
    (hs : ∀ u, α • (1 : Space d) ≤ S.P u) (hr : ∀ u, α • (1 : Space d) ≤ R.P u)
    (u : ℝ) :
    ‖(S.P u)⁻¹ - (R.P u)⁻¹‖ ≤ ‖α⁻¹ • (1 : Space d)‖ ^ 2 * ‖S.P u - R.P u‖ := by
  have he : IsUnit (S.P u) ↔ IsUnit (R.P u) :=
    iff_of_true (fiber_pos ha (hs u)).isUnit (fiber_pos ha (hr u)).isUnit
  rw [Matrix.inv_sub_inv he]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (S.weight_inverse_bound ha hs u) (norm_nonneg _))) (R.weight_inverse_bound ha hr u)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [norm_sub_rev]
  ring

theorem lpWeight_dist (S R : LineData d) (ha : 0 < α)
    (hs : ∀ u, α • (1 : Space d) ≤ S.P u) (hr : ∀ u, α • (1 : Space d) ≤ R.P u)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ u, ‖S.P u - R.P u‖ ≤ δ) :
    ‖S.lpWeight - R.lpWeight‖ ≤ (1 + ‖α⁻¹ • (1 : Space d)‖ ^ 2) * δ := by
  let c := ‖α⁻¹ • (1 : Space d)‖ ^ 2
  have hp : 0 ≤ c := sq_nonneg _
  have he : ∀ᵐ t ∂circleLaw, ‖(S.lpWeight - R.lpWeight) t‖ ≤ (1 + c) * δ := by
    filter_upwards [Lp.coeFn_sub S.lpWeight R.lpWeight,S.lpWeight_ae,R.lpWeight_ae]
      with t he hs' hr'
    rw [he,Pi.sub_apply,hs',hr',circleData,circleData,edgeField,edgeField]
    split
    · exact (h _).trans (le_mul_of_one_le_left hd (le_add_of_nonneg_right hp))
    split
    · exact (weight_inverse_dist S R ha hs hr _).trans
        (mul_le_mul (le_add_of_nonneg_left zero_le_one) (h _) (norm_nonneg _) (by positivity))
    · rw [sub_self,norm_zero]
      positivity
  simpa [c] using Lp.norm_le_of_ae_bound (by positivity) he

theorem lpWeight_tendsto (S : ℕ → LineData d) (R : LineData d) (ha : 0 < α)
    (hs : ∀ n u, α • (1 : Space d) ≤ (S n).P u) (hr : ∀ u, α • (1 : Space d) ≤ R.P u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, ‖(S n).P u - R.P u‖ < ε) :
    Tendsto (fun n => (S n).lpWeight) atTop (𝓝 R.lpWeight) := by
  let c := 1 + ‖α⁻¹ • (1 : Space d)‖ ^ 2
  have hc : 0 < c := by unfold c; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < (ε / 2) / c := by positivity
  filter_upwards [h _ hp] with n hn
  rw [dist_eq_norm]
  refine (lpWeight_dist (S n) R ha (hs n) hr hp.le (fun u => (hn u).le)).trans_lt ?_
  change c * (ε / 2 / c) < ε
  rw [mul_div_cancel₀ _ hc.ne']
  exact half_lt_self he

theorem weight_operator_tendsto (S : ℕ → LineData d) (R : LineData d) (ha : 0 < α)
    (hs : ∀ n u, α • (1 : Space d) ≤ (S n).P u) (hr : ∀ u, α • (1 : Space d) ≤ R.P u)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, ‖(S n).P u - R.P u‖ < ε) :
    Tendsto (fun n => circleMultiplier_transpose d (S n).lpWeight) atTop
      (𝓝 (circleMultiplier_transpose d R.lpWeight)) :=
  ((circleMultiplier_transpose d).continuous.tendsto _).comp (lpWeight_tendsto S R ha hs hr h)

end LieMemory
