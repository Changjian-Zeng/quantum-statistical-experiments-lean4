import ReadMatrix

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

variable {D : Type} [Fintype D]

def lengthSq (x : D → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem length_nn (x : D → ℂ) : 0 ≤ lengthSq x :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

theorem length_sub (x y : D → ℂ) :
    lengthSq (x-y) = lengthSq x + lengthSq y - 2 * (star y ⬝ᵥ x).re := by
  have h : (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
    rw [← Complex.conj_re (star x ⬝ᵥ y),← Complex.star_def,star_dotProduct,star_star]
  simp only [lengthSq,star_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re,h]
  ring

theorem step_value [DecidableEq D] {A : Sq D} (a : A.PosDef) (x y : D → ℂ) (t : ℝ) :
    inverseForm A (x - (t:ℂ) • y) = inverseForm A x + t^2 * inverseForm A y -
      2 * t * (star y ⬝ᵥ (A⁻¹ *ᵥ x)).re := by
  have h : (star x ⬝ᵥ (A⁻¹ *ᵥ y)).re = (star y ⬝ᵥ (A⁻¹ *ᵥ x)).re := by
    rw [← Complex.conj_re (star x ⬝ᵥ _),← Complex.star_def,star_dotProduct,star_star,
      star_mulVec,a.inv.1.eq,← dotProduct_mulVec]
  simp only [inverseForm,star_sub,star_smul,mulVec_sub,mulVec_smul,sub_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,h]
  ring

end CircleRead
#print axioms CircleRead.lengthSq
#print axioms CircleRead.length_nn
#print axioms CircleRead.length_sub
#print axioms CircleRead.step_value
