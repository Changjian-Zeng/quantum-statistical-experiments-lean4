import DiskData
import MenuSphere
import CircleCeiling
import CircleSeries

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real QuantumCommon BlockDiagMemory SingleSign TraceStates PeakForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {L : Type} [Fintype L] {J : Type*} {p : J → L → ℝ}
variable {c : L → ℝ} {g : Packet L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

variable [DecidableEq D]
theorem inverse_norm (A : Sq D) (x : D → ℂ) (q : ℂ) :
    inverseForm A (q • x) = ‖q‖ ^ 2 * inverseForm A x := by
  rw [inverseForm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, Complex.star_def, Complex.conj_mul',smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem envelope_norm (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) (W : Packet L)
    (y : L → ℝ) (x : W.D → ℂ) (q : ℂ) :
    envelope p N W y (q • x) = ‖q‖ ^ 2 * envelope p N W y x := by
  change (⨅ i, exp (CircleLimits.slope (p i) y) * inverseForm (N i W) (q • x)) =
    ‖q‖ ^ 2 * ⨅ i, exp (CircleLimits.slope (p i) y) * inverseForm (N i W) x
  rw [Real.mul_iInf_of_nonneg (sq_nonneg _)]
  apply iInf_congr
  intro i
  rw [inverse_norm,mul_left_comm]

omit [DecidableEq D] in
theorem line_of_scalar {B : (D → ℂ) → ℝ} (b : Continuous B)
    (h : ∀ v, v ≠ 0 → 0 < B v) (a : ∀ x, ∀ q : ℂ, B (q • x) = ‖q‖ ^ 2 * B x)
    (s : ∀ z v : D → ℂ, star z ⬝ᵥ z = 1 → (∀ r : ℂ, z + r • v ≠ 0) →
      ∀ Q : Polynomial ℂ, Q.eval 0 = 1 →
      B z ≤ ∫ w : Unit → ℂ, B (Q.eval (w ()) • (z + w () • v)) ∂directions Unit) :
    LineMean B := by
  intro z v u e
  have n : z ≠ 0 := by simpa using e 0
  have t : Continuous (fun w : Unit → ℂ => log (B (z + w () • v))) :=
    (b.comp (show Continuous (fun w : Unit → ℂ => z + w () • v) by fun_prop)).log
      fun w => (h _ (e (w ()))).ne'
  apply (log_le_iff_le_exp (h _ n)).mpr
  apply scalar_poly t (analytic_ceiling _ t) circle_series
  intro Q q
  refine (s z v u e Q q).trans_eq (integral_congr_ae (Eventually.of_forall fun w => ?_))
  simp only [a,exp_log (h _ (e (w ())))]

end SphereCalculus
#print axioms SphereCalculus.inverse_norm
#print axioms SphereCalculus.envelope_norm
#print axioms SphereCalculus.line_of_scalar
