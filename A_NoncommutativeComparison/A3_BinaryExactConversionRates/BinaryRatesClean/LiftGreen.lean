import ShellLift

noncomputable section
namespace SphereMoments
open Matrix QCert MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] {f g : FieldSpace D}

theorem lift_pairing (e : Vanishes (f - g)) (B : (D → ℂ) → ℝ) (m : ℕ)
    (k : FieldSpace D) : pairing B m f k = pairing B m g k := by
  apply integral_congr_ae
  filter_upwards [directions_unit D] with z hz
  have eq : f z = g z := sub_eq_zero.mp (e z hz)
  rw [eq]

theorem lift_mass (e : Vanishes (f - g)) (B : (D → ℂ) → ℝ) (m : ℕ) :
    mass B m f = mass B m g := by
  apply integral_congr_ae
  filter_upwards [directions_unit D] with z hz
  have eq : f z = g z := sub_eq_zero.mp (e z hz)
  rw [eq]

theorem lift_green (e : Vanishes (f - g)) {B : (D → ℂ) → ℝ} {m : ℕ} {t : ℝ}
    {v : C(D → ℂ, D → ℂ)} {k : FieldSpace D} {M H : (D → ℂ) → Sq D}
    {w r : C(D → ℂ, D → ℂ)} (h : GreenFields B m t v g k M H w r) :
    GreenFields B m t v f k M H w r :=
  ⟨h.tangent, h.skew, h.curvature, h.comm, (lift_pairing e _ m k).trans h.orth,
    (lift_mass e _ m).trans h.first, h.second, h.finite⟩

end SphereMoments

#print axioms SphereMoments.lift_pairing
#print axioms SphereMoments.lift_mass
#print axioms SphereMoments.lift_green
