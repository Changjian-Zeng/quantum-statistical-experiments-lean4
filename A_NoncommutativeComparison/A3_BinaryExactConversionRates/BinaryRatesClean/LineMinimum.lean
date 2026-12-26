import MixedData
import ShearChange

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 420000

variable {D : Type} [Fintype D]

variable {B : (D → ℂ) → ℝ} {x y : D → ℂ}

theorem unit_ne {z : D → ℂ} (u : star z ⬝ᵥ z = 1) : z ≠ 0 := by
  intro e
  simp [e] at u

theorem shear_continuous (x y : D → ℂ) :
    Continuous (fun u : ℂ × (D → ℂ) => shear x y u.1 u.2) := by
  unfold shear dotProduct
  fun_prop

theorem value_cont (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (h : FramePair x y) (n : ℕ)
    (a : ℂ) {z : D → ℂ} (e : z ≠ 0) :
    ContinuousAt (fun u : ℂ × (D → ℂ) => shearValue B x y n u.1 u.2) (a,z) := by
  have k := (b.comp (shear_continuous x y)).continuousAt (x := (a,z))
  have c : Continuous (fun u : ℂ × (D → ℂ) => axisCoord x u.2) := by
    unfold axisCoord dotProduct; fun_prop
  exact (c.pow n).continuousAt.mul (k.log (scale_positive s p (shear_ne h a e)).ne')

variable [Nonempty D]

theorem family_int (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (h : FramePair x y) (n : ℕ) (r : ℝ) :
    Integrable (shearFamily B x y n r) (mixMeasure D) := by
  refine mix_int fun w z _ u => ?_
  let L : ((Unit → ℂ) × (D → ℂ)) → ℂ × (D → ℂ) :=
    fun u => ((r:ℂ)*u.1 (),u.2)
  let J := fun u : ℂ × (D → ℂ) => shearValue B x y n u.1 u.2
  have cl : Continuous L := by unfold L; fun_prop
  have cj : ContinuousAt J (L (w,z)) := value_cont b p s h n _ (unit_ne u)
  change ContinuousAt (J ∘ L) (w,z)
  exact cj.comp cl.continuousAt

theorem family_minimum (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (h : FramePair x y) (l : LineMean B) (n : ℕ) (r : ℝ) :
    (∫ u, shearFamily B x y n 0 u ∂mixMeasure D) ≤
      ∫ u, shearFamily B x y n r u ∂mixMeasure D := by
  let _ := directions_prob D
  let _ := directions_prob Unit
  have i := family_int b p s h n 0
  have j := family_int b p s h n r
  rw [mixMeasure,integral_prod_symm _ i,integral_prod_symm _ j]
  refine integral_mono_ae i.integral_prod_right j.integral_prod_right ?_
  filter_upwards [directions_unit D] with z u
  let v := ((r:ℂ)*(star x ⬝ᵥ z)) • y
  have eq (c : ℂ) : z + c • v = shear x y ((r:ℂ)*c) z := by
    unfold shear v
    rw [smul_smul,mul_left_comm,← mul_assoc]
  have e := l z v u (fun c => (eq c).symm ▸ shear_ne h _ (unit_ne u))
  simp_rw [eq] at e
  simp only [shearFamily,shearValue,Complex.ofReal_zero,zero_mul,
    show shear x y 0 z = z by simp [shear],
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left e (pow_nonneg (sq_nonneg _) n)

end SphereCalculus
#print axioms SphereCalculus.unit_ne
#print axioms SphereCalculus.shear_continuous
#print axioms SphereCalculus.value_cont
#print axioms SphereCalculus.family_int
#print axioms SphereCalculus.family_minimum
