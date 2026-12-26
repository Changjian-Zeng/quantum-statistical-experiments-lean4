import CircleScalar
import CircleAnalytic
import CircleDensity

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Polynomial
theorem analytic_ceiling (g : (Unit → ℂ) → ℝ) (b : Continuous g) : AnalyticCeiling g := by
  let _ := directions_prob Unit
  intro ε e
  obtain ⟨_,a,j,k,t⟩ := circle_density g b (ε/2) (half_pos e)
  obtain ⟨P,p⟩ := circle_analytic a j k
  have r (w : Unit → ℂ) (u : star w ⬝ᵥ w = 1) : |(P.eval (w ())).re - g w| < ε/2 := by
    rw [p w u]
    have l := (Complex.abs_re_le_norm _).trans_lt (t w u)
    simpa using l
  have h : (P.eval 0).re ≤ (∫ w, g w ∂directions Unit) + ε/2 := by
    have i : Integrable g (directions Unit) := shell_int fun _ _ => b.continuousAt
    have o : Integrable (fun _ : Unit → ℂ => ε/2) (directions Unit) := integrable_const _
    have z : Integrable (fun w : Unit → ℂ => (P.eval (w ())).re) (directions Unit) :=
      shell_int fun _ _ => (Complex.continuous_re.comp (P.continuous.comp
        (show Continuous (fun w : Unit → ℂ => w ()) from continuous_apply ()))).continuousAt
    have s : (∫ w, g w ∂directions Unit) + ε/2 = ∫ w, g w + ε/2 ∂directions Unit := by
      rw [integral_add i o, integral_const, probReal_univ, one_smul]
    rw [← circle_center P,s]
    apply integral_mono_ae z (i.add o)
    filter_upwards [directions_unit Unit] with w u
    change (P.eval (w ())).re ≤ g w + ε/2
    linarith [(abs_lt.mp (r w u)).2]
  refine ⟨C ((2:ℂ)⁻¹) * (C (P.eval 0) - P), by simp, fun w u => ?_⟩
  rw [eval_mul,eval_sub,eval_C,eval_C,← Complex.ofReal_ofNat,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.sub_re]
  linarith [(abs_lt.mp (r w u)).1]

end SphereCalculus
#print axioms SphereCalculus.analytic_ceiling
