import Mathlib.Analysis.Normed.Algebra.GelfandFormula

noncomputable section
namespace CommonForms
open Filter
open scoped ENNReal

theorem radius_lower {A : Type*} [SeminormedRing A] (x : A) {r : ℝ} (hr : 0 < r)
    (p : ∀ n : ℕ, 0 < n → r^n ≤ ‖x^n‖) : r ≤ gelfandRadius x := by
  refine ge_of_tendsto (tendsto_gelfandRadius x) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (Real.pow_rpow_inv_natCast hr.le hn.ne').symm.trans_le
    (Real.rpow_le_rpow (pow_pos hr n).le (p n hn) (inv_nonneg.mpr (Nat.cast_nonneg n)))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem radius_bound {x : A} {z : ℂ} (hz : z ∈ spectrum ℂ x) : ‖z‖ ≤ ‖x‖ := by
  have le : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ x := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k : ℂ => fun _ : k ∈ spectrum ℂ x => (‖k‖₊ : ℝ≥0∞)) z hz
  rw [spectrum.spectralRadius_eq_gelfandRadius] at le
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (gelfandRadius_nonneg x)] at h
  exact h.trans (gelfandRadius_le_norm x)

theorem radius_point [Nontrivial A] (x : A) :
    ∃ z ∈ spectrum ℂ x, ‖z‖ = gelfandRadius x := by
  obtain ⟨z, hz, e⟩ := spectrum.exists_nnNorm_eq_spectralRadius x
  rw [spectrum.spectralRadius_eq_gelfandRadius] at e
  have eq := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_ofReal (gelfandRadius_nonneg x)] at eq
  exact ⟨z, hz, eq⟩

end CommonForms
#print axioms CommonForms.radius_lower
#print axioms CommonForms.radius_bound
#print axioms CommonForms.radius_point
