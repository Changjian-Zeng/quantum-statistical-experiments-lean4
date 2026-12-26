import VerticalClip
import AiryEquation

noncomputable section
namespace AngleVertical
open Real MeasureTheory Set Filter Topology AngleArc

def density (Λ v : ℝ) := exp (-(v^2))*cos ((Λ-1)*v + v^3/3)
def majorant (v : ℝ) := exp (-(2/π^2)*v^2)

theorem density_eq (Λ v : ℝ) :
    density Λ v = exp (Λ-1/3)*AiryEquation.re 1 Λ v := by
  rw [density,AiryEquation.re,AiryEquation.amp,AiryEquation.height,AiryEquation.phase,
    ← mul_assoc,← Real.exp_add]
  congr 2 <;> ring

theorem line_integral (Λ : ℝ) :
    (2*π)⁻¹ * (∫ v, density Λ v) = exp (Λ-1/3)*AiryEquation.value Λ := by
  simp_rw [density_eq]
  rw [integral_const_mul,AiryEquation.value,AiryEquation.line]
  ring

theorem majorant_integrable : Integrable majorant :=
  integrable_exp_neg_mul_sq (show 0 < 2/π^2 by positivity)

variable {ι : Type*} {l : Filter ι} {p : ι → Row} {a Λ : ℝ}

theorem clip_limit (ha : 0 < a) (hl : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (hp : ∀ v : ℝ, Tendsto (fun n => (p n).profile v) l (𝓝 (density Λ v))) (v : ℝ) :
    Tendsto (fun n => (p n).clipped a v) l (𝓝 (density Λ v)) := by
  have h := hl.mul_const v
  rw [zero_mul] at h
  apply (hp v).congr'
  filter_upwards [h.eventually_const_lt (neg_neg_of_pos ha),h.eventually_lt_const ha]
    with n hn hm
  exact ((p n).clipped_eq (a := a) (v := v) ⟨hn,hm.le⟩).symm

theorem clipped_integral_limit [l.IsCountablyGenerated] (ha : 0 < a) (hb : a ≤ π)
    (hl : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (hc : ∀ᶠ n in l, 1 ≤ curve (p n).c (p n).s (p n).R (p n).N (p n).j * (p n).lam^2)
    (hp : ∀ v : ℝ, Tendsto (fun n => (p n).profile v) l (𝓝 (density Λ v))) :
    Tendsto (fun n => ∫ v, (p n).clipped a v) l (𝓝 (∫ v, density Λ v)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n => (p n).clipped a) majorant ?_ ?_ majorant_integrable ?_
  · exact Eventually.of_forall fun n => ((p n).clipped_measurable a).aestronglyMeasurable
  · filter_upwards [hc] with n hn
    exact Eventually.of_forall ((p n).clipped_bound hn hb)
  exact Eventually.of_forall (clip_limit ha hl hp)

end AngleVertical