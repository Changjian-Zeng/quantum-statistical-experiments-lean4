import MixedData

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

theorem second_sign {f g : ℝ → ℝ} {a : ℝ} (p : ∀ r, f 0 ≤ f r)
    (d : ∀ r, HasDerivAt f (g r) r) (e : HasDerivAt g a 0) : 0 ≤ a := by
  by_contra! ha
  have k : IsLocalMin f 0 := Eventually.of_forall p
  have l := k.hasDerivAt_eq_zero (d 0)
  have v := e.tendsto_slope_zero_right.eventually (gt_mem_nhds ha)
  obtain ⟨δ,hd,b⟩ := Metric.mem_nhdsWithin_iff.mp v
  obtain ⟨s,u,m⟩ := exists_hasDerivAt_eq_slope f g hd
    (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt).continuousOn (fun r _ => d r)
  have q : s ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos u.1]; exact u.2
  have j : s⁻¹ • (g (0+s) - g 0) < 0 := b ⟨q,u.1⟩
  rw [l,zero_add,sub_zero,smul_eq_mul,m,sub_zero] at j
  exact j.not_ge (mul_nonneg (inv_nonneg.mpr u.1.le) (div_nonneg (sub_nonneg.mpr (p δ)) hd.le))

end SphereCalculus
#print axioms SphereCalculus.second_sign
