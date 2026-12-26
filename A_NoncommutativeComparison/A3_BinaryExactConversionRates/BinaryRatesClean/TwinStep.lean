import StepEnergy
import EnergyResidual

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

variable {D : Type} [Fintype D] [DecidableEq D]
theorem step_control {A : Sq D} (h : A.PosDef) {t r : ℝ} (ht : 0 < t)
    (_hr : 0 < r) (f : ∀ a, t * inverseForm A a ≤ lengthSq a)
    (g : ∀ a, r * (star a ⬝ᵥ A *ᵥ a).re ≤ t * lengthSq a)
    (x y a : D → ℂ) :
    inverseForm A (x - (t:ℂ) • a) + r *
      (inverseForm A x + (star y ⬝ᵥ A *ᵥ y).re - 2 * (star y ⬝ᵥ x).re) ≤
      inverseForm A x - 2*t * (star a ⬝ᵥ y).re + t * lengthSq (A⁻¹ *ᵥ x - (a+y)) := by
  rw [step_value h,residual_eq h,show A⁻¹ *ᵥ x - (a+y) = (A⁻¹ *ᵥ x - y) - a by abel,
    length_sub,dotProduct_sub,Complex.sub_re]
  linarith only [mul_le_mul_of_nonneg_left (f a) ht.le,g (A⁻¹ *ᵥ x - y)]

theorem step_constants (W : Packet L) [Nonempty W.D] [Nonempty L] :
    ∃ t r : ℝ, 0 < t ∧ 0 < r ∧ ∀ i, (∀ a, t * inverseForm (W.val i) a ≤ lengthSq a) ∧
    (∀ a, r * (star a ⬝ᵥ W.val i *ᵥ a).re ≤ t * lengthSq a) := by
  obtain ⟨_,C,_,p,h⟩ := uniform_quad W
  have : Nonempty (invInput W).D := ‹Nonempty W.D›
  obtain ⟨_,B,_,q,g⟩ := uniform_quad (invInput W)
  refine ⟨B⁻¹, B⁻¹ / C, by positivity,by positivity,fun i => ⟨fun a => ?_,fun a => ?_⟩⟩
  · rw [inv_mul_le_iff₀ q]
    exact (g i a).2
  · rw [div_mul_eq_mul_div,div_le_iff₀ p,mul_assoc,mul_comm (lengthSq a)]
    exact mul_le_mul_of_nonneg_left (h i a).2 (inv_nonneg.mpr q.le)

end CircleRead
#print axioms CircleRead.step_control
#print axioms CircleRead.step_constants
