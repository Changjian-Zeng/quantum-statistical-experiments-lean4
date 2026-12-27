import ArcFold
import ArcIntegral

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Set
open scoped Matrix.Norms.L2Operator ComplexConjugate Real ENNReal

variable {d : ℕ} {F : BoundaryCircle → Space d}

theorem arc_preimage (u : ℝ) :
    ∃ x ∈ Ioo (-(1:ℝ)/4) (1/4), rightArc x = u :=
  rightArc_bij.surjOn (mem_univ u)

def arcInverse (u : ℝ) : ℝ := (arc_preimage u).choose

theorem arcInverse_mem (u : ℝ) :
    arcInverse u ∈ Ioo (-(1:ℝ)/4) (1/4) :=
  (arc_preimage u).choose_spec.1

theorem rightArc_inverse (u : ℝ) : rightArc (arcInverse u) = u :=
  (arc_preimage u).choose_spec.2

theorem arcInverse_rightArc {x : ℝ} (hx : x ∈ Ioo (-(1:ℝ)/4) (1/4)) :
    arcInverse (rightArc x) = x :=
  rightArc_bij.injOn (arcInverse_mem _) hx (rightArc_inverse _)

theorem arc_period_map :
    MeasurePreserving (fun x : ℝ => (x : BoundaryCircle))
      (volume.restrict (Ioc (-(1:ℝ)/4) (3/4))) circleLaw := by
  have h := AddCircle.measurePreserving_mk 1 (-1 / 4)
  rw [show (-1/4 : ℝ) + 1 = 3/4 by norm_num, volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul] at h
  exact h

theorem right_arc_subset : Ioo (-(1:ℝ)/4) (1/4) ⊆ Ioc (-(1:ℝ)/4) (3/4) :=
  fun _ hx => ⟨hx.1, hx.2.le.trans (by norm_num)⟩

theorem right_arc_ae {p : BoundaryCircle → Prop} (h : ∀ᵐ t ∂circleLaw, p t) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo (-(1:ℝ)/4) (1/4)), p (x : BoundaryCircle) :=
  ae_mono (Measure.restrict_mono right_arc_subset le_rfl)
    (arc_period_map.quasiMeasurePreserving.ae h)

theorem odd_arc_sum {t : BoundaryCircle} (h : F (mirrorPoint t) = -F t) :
    ((π : ℂ) / 2) • (fourier (-1) t • F t +
      fourier (-1) (mirrorPoint t) • F (mirrorPoint t)) =
        (π * (fourier 1 t).re) • F t := by
  simp only [h, fourier_neg, mirror_character, map_neg, starRingEnd_self_apply,
    neg_smul, smul_neg, neg_neg]
  rw [← add_smul, add_comm, Complex.add_conj, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

theorem odd_integrable (hf : Integrable F circleLaw) :
    Integrable (fun u => rightDensity u • F ((arcInverse u : ℝ) : BoundaryCircle)) := by
  let D := fun u => F ((arcInverse u : ℝ) : BoundaryCircle)
  apply (rightArc_integrable_iff D).mp
  have h : IntegrableOn (fun x : ℝ => F (x : BoundaryCircle))
      (Ioc (-(1:ℝ)/4) (3/4)) := arc_period_map.integrable_comp_of_integrable hf
  have h₁ := h.mono_set right_arc_subset
  have hc : Continuous (fun x => π * jacCos x) := by unfold jacCos; fun_prop
  have h₂ : IntegrableOn (fun x : ℝ => (π * jacCos x) • F (x : BoundaryCircle))
      (Ioo (-(1:ℝ)/4) (1/4)) := by
    have hb (x : ℝ) : ‖π * jacCos x‖ ≤ π := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, jacCos]
      exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_cos_le_one _)
    exact h₁.bdd_smul (φ := fun x => π * jacCos x) π hc.aestronglyMeasurable
      (ae_of_all _ hb)
  refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mp h₂
  intro x hx
  simp only [D, arcInverse_rightArc hx]

theorem odd_first (hf : Integrable F circleLaw)
    (ho : ∀ᵐ t ∂circleLaw, F (mirrorPoint t) = -F t) :
    ((π : ℂ)/2) • firstMode F =
      ∫ u, rightDensity u • F ((arcInverse u : ℝ) : BoundaryCircle) := by
  let D := fun u => F ((arcInverse u : ℝ) : BoundaryCircle)
  rw [firstMode_integral hf, circle_arc_fold (hf.fourier_smul (-1)), ← integral_smul]
  refine Eq.trans ?_ (rightArc_integral D)
  apply integral_congr_ae
  filter_upwards [right_arc_ae ho, ae_restrict_mem measurableSet_Ioo] with x h hx
  simpa only [D, arcInverse_rightArc hx, jacCos_re] using odd_arc_sum h

end LieMemory
