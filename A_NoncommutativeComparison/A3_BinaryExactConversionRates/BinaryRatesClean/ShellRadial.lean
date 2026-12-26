import AreaIntegral
import RadialGaussian

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

attribute [local instance] base_haar shell_finite

theorem space_rank (D : Type) [Fintype D] :
    Module.finrank ℝ (Space D) = 2 * Fintype.card D := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace]

def rayMass (D : Type) [Fintype D] : ℝ :=
  ((Fintype.card D - 1).factorial : ℝ) / 2

theorem ray_mass_pos (D : Type) [Fintype D] : 0 < rayMass D :=
  half_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))

variable [Nonempty D]

theorem shell_radial {F : Space D → ℝ} {q s : Shell D → ℝ}
    (h : Integrable F (baseVol D)) (p : ∀ v, 0 < q v)
    (eq : ∀ v : Shell D, ∀ r : ℝ, 0 < r →
      F (r • v.val) = Real.exp (-(q v * r^2)) * s v) :
    Integrable (fun v => s v / (q v) ^ Fintype.card D) (shellArea D) ∧
    (∫ z, F z ∂baseVol D) =
      rayMass D * ∫ v, s v / (q v) ^ Fintype.card D ∂shellArea D := by
  have jt := ((polar_integrable_iff _).mp h).integral_prod_left
  have v := polar_volume h
  rw [space_rank] at jt v
  have e : (fun u : Shell D => ∫ r : Set.Ioi (0:ℝ), F (r.val • u.val)
      ∂Measure.volumeIoiPow (2*Fintype.card D - 1)) =
      fun u => rayMass D * (s u / (q u) ^ Fintype.card D) := by
    funext u
    simp_rw [show ∀ r : Set.Ioi (0:ℝ), F (r.val • u.val) =
      Real.exp (-(q u * r.val^2)) * s u from fun r => eq u _ r.property,
      integral_mul_const, (radial_gaussian Fintype.card_pos (p u)).2,rayMass]
    ring
  change Integrable (fun u : Shell D => ∫ r : Set.Ioi (0:ℝ), F (r.val • u.val)
      ∂Measure.volumeIoiPow (2*Fintype.card D - 1)) (shellArea D) at jt
  rw [e] at jt
  rw [e,integral_const_mul] at v
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (ray_mass_pos D).ne') _).mp jt,v⟩

theorem shell_integrable {F : Space D → ℝ} {s : Shell D → ℝ}
    (h : Integrable s (shellArea D))
    (eq : ∀ v : Shell D, ∀ r : ℝ, 0 < r → F (r • v.val) = Real.exp (-(r^2)) * s v) :
    Integrable F (baseVol D) := by
  rw [polar_integrable_iff,space_rank]
  have hg := (radial_gaussian (d := Fintype.card D) Fintype.card_pos one_pos).1
  refine (h.mul_prod hg).congr (Filter.Eventually.of_forall ?_)
  rintro ⟨v,r⟩
  simp only [eq v r.val r.property,mul_one,mul_comm]

end SphereMoments
#print axioms SphereMoments.space_rank
#print axioms SphereMoments.rayMass
#print axioms SphereMoments.ray_mass_pos
#print axioms SphereMoments.shell_radial
#print axioms SphereMoments.shell_integrable
