import UseExchange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! Second order Peano expansion at the origin in real normed spaces. -/
noncomputable section
namespace QuantumCommon
open Filter Asymptotics
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrate a first-order error bound on a ball with variable radius. -/
theorem arcTaylor_bound {g : E → F} {g' : E → E →L[ℝ] F}
    (h0 : g 0 = 0) (hd : ∀ᶠ x in 𝓝 0, HasFDerivAt g (g' x) x)
    (ho : g' =o[𝓝 0] (fun x => x)) :
    g =o[𝓝 0] (fun x => ‖x‖^2) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hd.and (ho.def hε))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with x hx
  have aux (y : E) (hy : y ∈ Metric.closedBall (0 : E) ‖x‖) :
      HasFDerivAt g (g' y) y ∧ ‖g' y‖ ≤ ε * ‖x‖ := by
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    rw [Metric.mem_ball,dist_zero_right] at hx
    obtain ⟨hd',hb⟩ := h (y := y) (by rw [dist_zero_right]; exact hy.trans_lt hx)
    exact ⟨hd',hb.trans (mul_le_mul_of_nonneg_left hy hε.le)⟩
  have he := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (aux y hy).1.hasFDerivWithinAt) (fun y hy => (aux y hy).2)
    (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0 : E) ‖x‖ by simp)
  simpa only [h0,sub_zero,Real.norm_eq_abs,abs_mul,abs_norm,
    sq,mul_assoc] using he

private theorem arcTaylor_quadratic (B : E →L[ℝ] E →L[ℝ] F)
    (hs : ∀ v w, B v w = B w v) (x : E) :
    HasFDerivAt (fun y => (1/2 : ℝ) • B y y) (B x) x := by
  have he := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have h := he.const_smul (1/2 : ℝ)
  convert h using 1
  · rfl
  ext y
  change B x y = (1/2 : ℝ) • (B x y + B y x)
  rw [hs y x]
  module

theorem arcTaylor_peano {f : E → F} (hf : ContDiffAt ℝ 2 f 0) :
    (fun x => f x - f 0 - fderiv ℝ f 0 x -
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 x x) =o[𝓝 0] (fun x => ‖x‖^2) := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.isSymmSndFDerivAt (by simp)
  apply arcTaylor_bound (g' := fun x => fderiv ℝ f x - fderiv ℝ f 0 -
    fderiv ℝ (fderiv ℝ f) 0 x)
  · simp
  · filter_upwards [hf.eventually (by simp)] with x hx
    have ht := ((hx.differentiableAt two_ne_zero).hasFDerivAt.sub_const (f 0)).sub
      (fderiv ℝ f 0).hasFDerivAt
    exact ht.sub (arcTaylor_quadratic _ hs.eq x)
  · simpa only [sub_zero] using hd.isLittleO

end QuantumCommon
