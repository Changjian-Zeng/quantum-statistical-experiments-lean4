import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius MeasureTheory Real Filter Topology Set
set_option maxHeartbeats 1200000

variable {u v w A B c R : ℝ}

theorem curve_density (hu : 0 < u) (x : ℝ) :
    curve u x = (√u)⁻¹ * exp (-(1/(2*u))*x^2) := by
  rw [curve, sub_eq_add_neg, exp_add, neg_div, exp_neg, exp_half, exp_log hu]
  congr 2
  ring

theorem curve_integrable_real (hu : 0 < u) : Integrable (curve u) := by
  simp_rw [show curve u = fun x => (√u)⁻¹ * exp (-(1/(2*u))*x^2) from funext (curve_density hu)]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*u))).const_mul _

theorem curve_volume (hu : 0 < u) : (∫ y, curve u y) = √(2*π) := by
  simp_rw [curve_density hu]
  rw [integral_const_mul, integral_gaussian, one_div, div_inv_eq_mul,
    show π * (2*u) = u * (2*π) by ring,
    sqrt_mul hu.le, inv_mul_cancel_left₀ (sqrt_pos.mpr hu).ne']

theorem curve_interval_limit (hu : 0 < u) :
    Tendsto (fun R : ℝ => ∫ y in Icc (-R) R, curve u y) atTop (𝓝 (√(2*π))) := by
  have eq : (⋃ R : ℝ, Icc (-R) R) = univ := by
    ext t
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨|t|,neg_abs_le t,le_abs_self t⟩⟩
  have mono : Monotone (fun R : ℝ => Icc (-R) R) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) mono
    (curve_integrable_real hu).integrableOn
  simpa only [eq,setIntegral_univ,curve_volume hu] using h

theorem curve_interval_upper (hu : 0 < u) (A c : ℝ) :
    (∫ y in Icc (-A) A, curve u (y-c)) ≤ √(2*π) := by
  apply le_trans (setIntegral_le_integral ((curve_integrable_real hu).comp_sub_right c)
    (Eventually.of_forall fun _ => (exp_pos _).le))
  rw [show (fun y => curve u (y-c)) = (fun y => curve u (y + (-c))) from
    funext fun _ => by rw [sub_eq_add_neg], integral_add_right_eq_self, curve_volume hu]

theorem curve_interval_lower (hu : 0 < u) (h : |c| + R ≤ A) :
    (∫ y in Icc (-R) R, curve u y) ≤ ∫ y in Icc (-A) A, curve u (y-c) := by
  have hi := ((curve_integrable_real hu).comp_sub_right c).indicator
    (measurableSet_Icc : MeasurableSet (Icc (-A) A))
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_add_right_eq_self ((Icc (-A) A).indicator (fun y => curve u (y-c))) c]
  apply integral_mono ((curve_integrable_real hu).indicator measurableSet_Icc) (hi.comp_add_right c)
  intro y
  by_cases hy : y ∈ Icc (-R) R
  · have ht : y + c ∈ Icc (-A) A := by
      have ht := le_abs_self c
      have ht' := neg_abs_le c
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    simp only [indicator_of_mem hy,indicator_of_mem ht,add_sub_cancel_right,le_refl]
  rw [indicator_of_notMem hy]
  exact indicator_nonneg (fun _ _ => (exp_pos _).le) _

end SymmetricReturn
