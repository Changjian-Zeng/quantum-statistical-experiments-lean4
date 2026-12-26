import DivGreen

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D] [DecidableEq D] {m : ℕ} {f : Poly D}

theorem comm_point (h : Order m f) (P : Poly D) (t : ℝ) {z : D → ℂ}
    (u : star z ⬝ᵥ z = 1) (i : D) :
    ev z (tang i (sphereLap (exponent P m t) f)) -
      ev z (rowDiv (exponent P m t) f i) =
        ((m : ℂ) + (Fintype.card D : ℂ)) * ev z (tang i f) +
        ((m : ℂ) * (t : ℂ)) * (levi P z *ᵥ column (grad f) z) i := by
  let v := fun j => ev z (tang j f)
  have w : ∑ j, star (z j) * ev z (tang j f) = 0 := row_zero f u
  rw [← map_sub,sphereLap,divTerm,tang_sum,rowDiv,divTerm,← Finset.sum_sub_distrib,map_sum]
  simp only [grad,adjoint_grad h,tangL_scale,exponent,tang_scale,map_sub,map_mul,map_add,
    map_natCast,ev_X,ev_Xbar,ev_C,apply_ite (ev z),map_one,map_zero]
  have l : ∑ j, ((if i=j then (1:ℂ) else 0) - z i * star (z j)) * ev z (tang j f) =
      ev z (tang i f) := by
    simp_rw [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,w]
    simp [ite_mul]
  have e : (levi P z *ᵥ column (grad f) z) i =
      ∑ j, ev z (tang i (tangL j P)) * ev z (tang j f) := rfl
  rw [e]
  simp only [mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,l]
  ring

theorem comm_field (h : Order m f) (P : Poly D) (t : ℝ) {z : D → ℂ}
    (u : star z ⬝ᵥ z = 1) :
    column (grad (sphereLap (exponent P m t) f)) z - column (rowDiv (exponent P m t) f) z =
      ((m : ℂ) + (Fintype.card D : ℂ)) • column (grad f) z +
        ((m : ℂ) * (t : ℂ)) • (levi P z *ᵥ column (grad f) z) := by
  ext i : 1
  exact comm_point h P t u i

end SphereCalculus
#print axioms SphereCalculus.comm_point
#print axioms SphereCalculus.comm_field
