import FieldLinear

noncomputable section
namespace SphereCalculus
open MvPolynomial SphereMoments
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem sphereLap_add (P f g : Poly D) :
    sphereLap P (f + g) = sphereLap P f + sphereLap P g := by
  unfold sphereLap divTerm grad dualTerm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [tang_add, tangL_add]
  ring

theorem sphereLap_scale (P : Poly D) (c : ℂ) (f : Poly D) :
    sphereLap P (C c * f) = C c * sphereLap P f := by
  unfold sphereLap divTerm grad dualTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tang_scale, tangL_scale]
  ring

def lapMap (P : Poly D) : Poly D →ₗ[ℝ] FieldSpace D where
  toFun f := field (sphereLap P f)
  map_add' f g := by
    apply ContinuousMap.ext
    intro z
    change ev z (sphereLap P (f + g)) = ev z (sphereLap P f) + ev z (sphereLap P g)
    rw [sphereLap_add, map_add]
  map_smul' r f := by
    apply ContinuousMap.ext
    intro z
    change ev z (sphereLap P (r • f)) = r • ev z (sphereLap P f)
    rw [← Complex.coe_smul, ← C_mul', sphereLap_scale, map_mul, ev_C, Complex.real_smul]

theorem lap_affine (P : Poly D) (m : ℕ) (t : ℝ) (f : Poly D) :
    lapMap (exponent P m t) f =
      lapMap 0 f + t • (lapMap (exponent P m 1) f - lapMap 0 f) := by
  apply ContinuousMap.ext
  intro z
  change ev z (sphereLap (exponent P m t) f) =
    ev z (sphereLap 0 f) + t • (ev z (sphereLap (exponent P m 1) f) - ev z (sphereLap 0 f))
  have zero (i : D) : tangL i (0 : Poly D) = 0 := by simp [tangL, dz, rz]
  simp only [sphereLap, divTerm, map_sum, Complex.real_smul, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dualTerm, exponent, tangL_scale, zero, map_add, map_sub, map_mul, ev_C,
    map_zero, Complex.ofReal_one]
  ring

theorem lap_zero (P : Poly D) : lapMap P 0 = 0 := map_zero _

end SphereCalculus

#print axioms SphereCalculus.sphereLap_add
#print axioms SphereCalculus.sphereLap_scale
#print axioms SphereCalculus.lapMap
#print axioms SphereCalculus.lap_affine
#print axioms SphereCalculus.lap_zero
