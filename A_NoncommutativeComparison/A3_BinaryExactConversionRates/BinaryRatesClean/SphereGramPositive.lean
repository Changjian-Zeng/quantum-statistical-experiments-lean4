import SymEvaluation

noncomputable section
namespace SphereMoments
open Matrix QCert CongruentForms CircleLimits RayForms MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

theorem weighted_positive {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {m : ℕ} (p : 0 < m) {v : ↥(typeSet D m) → ℂ} (n : v ≠ 0)
    {f : (D → ℂ) → ℝ} (a : ∀ z, star z ⬝ᵥ z = 1 → 0 < f z)
    (i : Integrable (fun z => f z * ‖star v ⬝ᵥ pureCoord m z‖^2) (directions D)) :
    0 < ∫ z, f z * ‖star v ⬝ᵥ pureCoord m z‖^2 ∂directions D := by
  have nn : 0 ≤ᵐ[directions D] (fun z => f z * ‖star v ⬝ᵥ pureCoord m z‖^2) :=
    (directions_unit D).mono fun z hz => mul_nonneg (a z hz).le (sq_nonneg _)
  refine (integral_nonneg_of_ae nn).lt_of_ne ?_
  intro zero
  have az := (integral_eq_zero_iff_of_nonneg_ae nn i).mp zero.symm
  have bz : (fun z => amplitude z m (symColumn D m *ᵥ v)) =ᵐ[directions D] (fun _ => 0) := by
    filter_upwards [directions_unit D, az] with z hz eq
    rw [sym_amplitude]
    exact (mul_eq_zero.mp eq).resolve_left (a z hz).ne'
  have eq := (frame_integral ((angular_measure D).integrable m p)
    ((angular_measure D).frame m p) (j := symColumn D m *ᵥ v) ⟨v, rfl⟩).2
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, sym_iso, one_mulVec,
    integral_congr_ae bz, integral_zero, mul_zero] at eq
  have pos : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.mpr n
  exact (Complex.pos_iff.mp pos).1.ne' eq

end SphereMoments

#print axioms SphereMoments.weighted_positive
