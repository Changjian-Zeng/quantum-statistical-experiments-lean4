import KernelTests
import SymbolIntegral
import KernelExpand
import KernelOrder
import AxisLevi

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

omit [Fintype D] in
theorem scalar_C (P : Poly D) (r : ℝ) : r • P = C (r:ℂ) * P := by
  rw [← Complex.coe_smul, MvPolynomial.smul_eq_C_mul]

def realEval (x : D → ℂ) : Poly D →ₗ[ℝ] ℝ where
  toFun P := (ev x P).re
  map_add' := by intro f g; rw [map_add,Complex.add_re]
  map_smul' := by
    intro r f
    simp only [scalar_C,map_mul,ev_C,Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul]

theorem form_scale (P : Poly D) (r : ℝ) (x : D → ℂ) :
    levi (r • P) x = r • levi P x := by
  ext i j : 1
  simp only [levi,Matrix.of_apply,Matrix.smul_apply,scalar_C,tangL_scale,tang_scale,
    map_mul,ev_C,Complex.real_smul]

def realLevi (x y : D → ℂ) : Poly D →ₗ[ℝ] ℝ where
  toFun P := quad (levi P x) y
  map_add' := by
    intro f g
    have a : levi (f + g) x = levi f x + levi g x := by
      ext i j : 1
      simp only [levi,Matrix.of_apply,tangL_add,tang_add,map_add,Matrix.add_apply]
    rw [a,quad,quad,quad,add_mulVec,dotProduct_add,Complex.add_re]
  map_smul' := by
    intro r f
    rw [form_scale,quad,quad,smul_mulVec,dotProduct_smul,← Complex.coe_smul,
      smul_eq_mul,Complex.re_ofReal_mul]
    rfl

theorem real_kernel {g : (D → ℂ) → ℝ} {n : ℕ} {P : Poly D}
    (r : Represents (KernelSymbol g n) P) (x : D → ℂ) :
    (ev x P).re = ∫ z, axisCoord x z ^ n * g z ∂directions D := by
  refine (r (realEval x)).trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  change (ev x (KernelSymbol g n z)).re = _
  rw [KernelSymbol,map_mul,map_pow,ev_C,overlap_ev,← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, axisCoord, star_dotProduct z x,norm_star,mul_comm]
  rfl

end SphereCalculus
#print axioms SphereCalculus.scalar_C
#print axioms SphereCalculus.realEval
#print axioms SphereCalculus.form_scale
#print axioms SphereCalculus.realLevi
#print axioms SphereCalculus.real_kernel
