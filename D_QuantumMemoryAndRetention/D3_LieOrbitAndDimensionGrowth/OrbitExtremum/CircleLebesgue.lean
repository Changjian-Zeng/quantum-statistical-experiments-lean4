import LineFamilies
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace LieMemory
open Filter Metric MeasureTheory Topology

theorem circle_closedBall_mass (s : BoundaryCircle) (r : ℝ) :
    circleLaw (closedBall s r) = ENNReal.ofReal (min 1 (2 * r)) := by
  have hv : (volume : Measure BoundaryCircle) = circleLaw := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  rw [← hv,AddCircle.volume_closedBall]

theorem circle_doubling : IsUnifLocDoublingMeasure circleLaw := by
  refine ⟨2,?_⟩
  filter_upwards [(gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr
  intro s
  rw [circle_closedBall_mass,circle_closedBall_mass,min_eq_right (by linarith),
    min_eq_right (by linarith),ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem circle_lebesgue {f : BoundaryCircle → ℂ} (hf : Integrable f circleLaw) :
    ∀ᵐ s ∂circleLaw, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      (∫ t in closedBall s r, ‖f t - f s‖ ∂circleLaw) ≤ ε * r := by
  let := circle_doubling
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    circleLaw hf.locallyIntegrable 0] with s hs
  have t : Tendsto (fun r : ℝ => ⨍ y in closedBall s r, ‖f y - f s‖ ∂circleLaw)
      (𝓝[>] 0) (𝓝 0) :=
    hs (fun _ => s) id tendsto_id (Eventually.of_forall (fun r => by simp))
  intro ε hε
  have b : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ y in closedBall s r, ‖f y - f s‖ ∂circleLaw) ≤ ε*r := by
    filter_upwards [t.eventually (gt_mem_nhds (half_pos hε)),
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r h hr hp
    change 0 < r at hp
    have v : circleLaw.real (closedBall s r) = 2*r := by
      rw [measureReal_def,circle_closedBall_mass,min_eq_right (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
    rw [← measure_smul_setAverage _ (measure_ne_top circleLaw _),v,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 2*r)).trans_eq (by ring)
  obtain ⟨δ,hδ,e⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp b
  exact ⟨δ,hδ,fun r hr hr' => e ⟨hr,hr'⟩⟩

end LieMemory
