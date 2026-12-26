import TiltSmooth
import ShellDerivative
import GramPosDef

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

variable {x : D → ℂ} {B : (D → ℂ) → ℝ} {m : ℕ}

theorem continuous_power (m : ℕ) : Continuous (powerGram (D:=D) m) := by
  refine continuous_matrix fun i j => ?_
  exact ((continuous_apply i).comp (continuous_pure m)).mul
    ((continuous_apply j).comp (continuous_pure m)).star

theorem kernel_cont {f : ℝ → (D → ℂ) → ℝ} {t z}
    (c : ContinuousAt (Function.uncurry f) (t,z)) (m : ℕ) :
    ContinuousAt (Function.uncurry (fun s w => f s w • powerGram m w)) (t,z) :=
  c.smul ((continuous_power m).comp continuous_snd).continuousAt

variable [Nonempty D]

theorem kernel_int {f : ℝ → (D → ℂ) → ℝ} (m : ℕ) (t : ℝ)
    (c : ∀ z, star z ⬝ᵥ z = 1 → ContinuousAt (Function.uncurry f) (t,z)) :
    Integrable (fun z => f t z • powerGram m z) (directions D) := by
  refine shell_int fun z v => ?_
  exact (kernel_cont (c z v) m).comp (f := fun z => (t,z))
    (continuous_const.prodMk continuous_id).continuousAt

theorem kernel_deriv {f g : ℝ → (D → ℂ) → ℝ} (m : ℕ)
    (c : ∀ t z, star z ⬝ᵥ z = 1 → ContinuousAt (Function.uncurry f) (t,z))
    (d : ∀ t z, star z ⬝ᵥ z = 1 → ContinuousAt (Function.uncurry g) (t,z))
    (h : ∀ t z, star z ⬝ᵥ z = 1 → HasDerivAt (fun s => f s z) (g t z) t) (t : ℝ) :
    HasDerivAt (fun s => densityGram (f s) m) (densityGram (g t) m) t :=
  shell_deriv (fun s z v => kernel_cont (c s z v) m)
    (fun s z v => kernel_cont (d s z v) m) (fun s z v => (h s z v).smul_const (powerGram m z)) t

theorem gram_smooth (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (m : ℕ) :
    (∀ t, HasDerivAt (gramAt B x m) (gramOne B x m t) t) ∧
    (∀ t, HasDerivAt (gramOne B x m) (gramTwo B x m t) t) :=
  ⟨kernel_deriv m (fun t z v => weight_zero_cont b u m t z v (p z v))
     (fun t z v => weight_one_cont b u m t z v (p z v)) (weight_zero_deriv B u m),
   kernel_deriv m (fun t z v => weight_one_cont b u m t z v (p z v))
     (fun t z v => weight_two_cont b u m t z v (p z v)) (weight_one_deriv B u m)⟩

theorem weight_int (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (m : ℕ) (t : ℝ) :
    Integrable (fun z => weightZero B x m t z • powerGram m z) (directions D) :=
  kernel_int m t (fun z v => weight_zero_cont b u m t z v (p z v))

theorem gram_positive (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (t : ℝ) : (gramAt B x m t).PosDef := by
  refine density_pos hm (fun z v => ?_) (weight_int b p u m t)
  exact div_pos (inv_pos.mpr (pow_pos (height_pos (axis_mem u v) _) _)) (pow_pos (p z v) _)

end SphereMoments
#print axioms SphereMoments.continuous_power
#print axioms SphereMoments.kernel_cont
#print axioms SphereMoments.kernel_int
#print axioms SphereMoments.kernel_deriv
#print axioms SphereMoments.gram_smooth
#print axioms SphereMoments.weight_int
#print axioms SphereMoments.gram_positive
