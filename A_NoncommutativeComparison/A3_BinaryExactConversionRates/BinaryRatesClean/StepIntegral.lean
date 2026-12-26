import IntegralCompare
import TwinStep
import PairCircle

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

def flux (W : Packet L) (P : W.D → Polynomial ℂ) (i : L) (w : Unit → ℂ) : W.D → ℂ :=
  (W.val i)⁻¹ *ᵥ vecAt P (w ())

omit [Fintype L] in
theorem flux_cont (P : W.D → Polynomial ℂ) (i : L) : Continuous (flux W P i) := by
  have t : Continuous (fun w : Unit → ℂ => vecAt P (w ())) :=
    (vec_cont P).comp (continuous_apply ())
  unfold flux mulVec dotProduct
  fun_prop

def errorAt (k : PhaseLabel L) (W : Packet L) (P A Q : W.D → Polynomial ℂ) (w : Unit → ℂ) :=
  lengthSq (flux W P (k.pick w) w - (vecAt A (w ()) + star (vecAt Q (w ()))))

theorem step_integral {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (h : ∀ i, (∀ a, t * inverseForm (W.val i) a ≤ lengthSq a) ∧
      (∀ a, r * (star a ⬝ᵥ W.val i *ᵥ a).re ≤ t * lengthSq a))
    (P A Q : W.D → Polynomial ℂ) (z : vecAt A 0 = 0)
    (i : Integrable (errorAt k W P A Q) (directions Unit)) :
    low k W (vecAt P 0) + r * (labelEnergy W 0 k.pick P +
      labelEnergy (twin W) 0 k.pick Q - 2 * (vecAt Q 0 ⬝ᵥ vecAt P 0).re) ≤
    labelEnergy W 0 k.pick P + t * ∫ w, errorAt k W P A Q w ∂directions Unit := by
  let T := P - (t:ℂ) • A
  have b := label_int W 0 k.pick k.meas P
  have a := label_int W 0 k.pick k.meas T
  have d := label_int (twin W) 0 k.pick k.meas Q
  have m := compare_step t r a b d (integrable_pair Q P) (integrable_pair A Q) i (by
    intro w
    have l := step_control (W.hp (k.pick w)) ht hr (h _).1 (h _).2
      (vecAt P (w ())) (star (vecAt Q (w ()))) (vecAt A (w ()))
    have symm : (star (vecAt A (w ())) ⬝ᵥ star (vecAt Q (w ()))).re =
        (vecAt A (w ()) ⬝ᵥ vecAt Q (w ())).re := by
      rw [← Complex.conj_re (vecAt A (w ()) ⬝ᵥ vecAt Q (w ())),← Complex.star_def,star_dotProduct,
        star_star,dotProduct_comm]
    have tw := twin_form W (k.pick w) (vecAt Q (w ()))
    rw [star_star] at tw
    rw [symm,star_star,← tw] at l
    simp only [T,vec_sub,vec_smul,labelForm,Pi.zero_apply,Real.exp_zero,one_mul]
    exact l)
  rw [pair_center,pair_center,z,zero_dotProduct,Complex.zero_re,mul_zero,sub_zero] at m
  have n := low_le k W T
  rw [show vecAt T 0 = vecAt P 0 by simp only [T,vec_sub,vec_smul,z,smul_zero,sub_zero]] at n
  exact (add_le_add_left n _).trans m

end CircleRead
#print axioms CircleRead.flux
#print axioms CircleRead.flux_cont
#print axioms CircleRead.errorAt
#print axioms CircleRead.step_integral
