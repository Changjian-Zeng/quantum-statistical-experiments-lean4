import FirstMode
import ExpLine

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Real ENNReal

variable {d : ℕ} {D : ℝ → Space d} {B : ℝ}

theorem firstMode_integral {F : BoundaryCircle → Space d} (hf : Integrable F circleLaw) :
    firstMode F = ∫ t, fourier (-1) t • F t ∂circleLaw := by
  apply Matrix.ext
  intro i j
  let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact e.integral_comp_comm (hf.fourier_smul (-1))

theorem circle_arc_fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : BoundaryCircle → E} (hg : Integrable g circleLaw) :
    (∫ t, g t ∂circleLaw) = ∫ x in Set.Ioo (-(1:ℝ)/4) (1/4),
      g (x : BoundaryCircle) + g (mirrorPoint (x : BoundaryCircle)) := by
  let f (x : ℝ) := g (x : BoundaryCircle)
  have h := AddCircle.measurePreserving_mk 1 (-1 / 4)
  rw [show (-1/4 : ℝ) + 1 = 3/4 by norm_num, volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul] at h
  have hf : IntegrableOn f (Set.Ioc (-1/4) (3/4)) :=
    h.integrable_comp_of_integrable hg
  have h₁ : IntervalIntegrable f volume (-1/4) (1/4) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    exact hf.mono_set (Set.Ioc_subset_Ioc le_rfl (by norm_num))
  have h₂ : IntervalIntegrable f volume (1/4) (3/4) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    exact hf.mono_set (Set.Ioc_subset_Ioc (by norm_num) le_rfl)
  have e := AddCircle.intervalIntegral_preimage 1 (-1/4) g
  rw [show (-1/4 : ℝ) + 1 = 3/4 by norm_num, volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul] at e
  have r := (h₂.comp_sub_left (1/2)).symm
  have e₁ : (1/2 : ℝ) - 1/4 = 1/4 := by norm_num
  have e₂ : (1/2 : ℝ) - 3/4 = -1/4 := by norm_num
  have e₃ : (1/2 : ℝ) - -1/4 = 3/4 := by norm_num
  rw [e₁, e₂] at r
  have eq := intervalIntegral.integral_comp_sub_left (a := -1/4) (b := 1/4) f (1/2)
  rw [e₁, e₃] at eq
  calc
    _ = ∫ x in (-1/4)..(3/4), f x := e.symm
    _ = ∫ x in (-1/4)..(1/4), f x + f (1/2 - x) := by
      rw [intervalIntegral.integral_add h₁ r, eq,
        intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      simp only [f, AddCircle.coe_sub, mirrorPoint]

theorem arc_character (x : ℝ) :
    (fourier 1 (x : BoundaryCircle)).re = Real.cos (2 * π * x) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem arc_character_pos {x : ℝ} (hx : x ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    0 < (fourier 1 (x : BoundaryCircle)).re := by
  rw [arc_character]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hx.1 Real.pi_pos]
  · nlinarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos]

theorem signed_arc_pair (D : ℝ → Space d) {t : BoundaryCircle}
    (ht : 0 < (fourier 1 t).re) :
    ((π : ℂ)/2) • (fourier (-1) t • signedData D t +
        fourier (-1) (mirrorPoint t) • signedData D (mirrorPoint t)) =
      (π * (fourier 1 t).re) • D (boundaryHeight (fourier 1 t)) := by
  have he : boundaryHeight (-conj (fourier 1 t)) = boundaryHeight (fourier 1 t) := by
    simp [boundaryHeight]
  simp only [signedData, fourier_neg, mirror_character, Complex.neg_re,
    Complex.conj_re, he, ite_eq_left ht, ite_eq_right (not_lt.mpr (neg_neg_of_pos ht).le),
    ite_eq_left (neg_neg_of_pos ht), map_neg, starRingEnd_self_apply, neg_smul,
    smul_neg, neg_neg]
  rw [← add_smul, add_comm, Complex.add_conj, smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

theorem signed_first (hm : Measurable D) (hb : ∀ u, ‖D u‖ ≤ B) :
    ((π : ℂ)/2) • firstMode (signedData D) =
      ∫ x in Set.Ioo (-(1:ℝ)/4) (1/4),
        (π * Real.cos (2*π*x)) • D (boundaryHeight (fourier 1 (x : BoundaryCircle))) := by
  have hi := (signedData_memLp hm hb).integrable (by simp)
  rw [firstMode_integral hi, circle_arc_fold (hi.fourier_smul (-1)), ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simpa only [arc_character] using signed_arc_pair D (arc_character_pos hx)

end LieMemory
