import ShearData

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real
def AnalyticCeiling (g : (Unit → ℂ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧
    ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      2 * (P.eval (w ())).re + g w ≤ (∫ u, g u ∂directions Unit) + ε

def SeriesApprox : Prop :=
  ∀ P : Polynomial ℂ, P.eval 0 = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      |‖Q.eval (w ())‖ ^ 2 - exp (2 * (P.eval (w ())).re)| < ε

theorem scalar_poly {g : (Unit → ℂ) → ℝ} {a : ℝ} (c : Continuous g)
    (b : AnalyticCeiling g) (s : SeriesApprox)
    (h : ∀ Q : Polynomial ℂ, Q.eval 0 = 1 →
      a ≤ ∫ w : Unit → ℂ, ‖Q.eval (w ())‖ ^ 2 * exp (g w) ∂directions Unit) :
    a ≤ exp (∫ w, g w ∂directions Unit) := by
  let _ := directions_prob Unit
  let m := ∫ w, g w ∂directions Unit
  let K := ∫ w, exp (g w) ∂directions Unit
  have t : Tendsto (fun ε : ℝ => exp (m + ε) + ε * K) (𝓝[>] 0) (𝓝 (exp m)) := by
    have c₁ : Continuous (fun ε : ℝ => exp (m + ε) + ε * K) := by fun_prop
    simpa [ContinuousWithinAt] using c₁.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε ep
  obtain ⟨P,p,u⟩ := b ε ep
  obtain ⟨Q,q,v⟩ := s P p ε ep
  have l : Integrable (fun w : Unit → ℂ => ‖Q.eval (w ())‖ ^ 2 * exp (g w))
      (directions Unit) := by
    have f : Continuous (fun w : Unit → ℂ => Q.eval (w ())) :=
      Q.continuous.comp (continuous_apply ())
    exact shell_int fun _ _ => ((f.norm.pow 2).mul c.rexp).continuousAt
  have i : Integrable (fun w => exp (g w)) (directions Unit) :=
    shell_int fun _ _ => c.rexp.continuousAt
  have j : Integrable (fun _ : Unit → ℂ => exp (m + ε)) (directions Unit) := integrable_const _
  have eq : exp (m + ε) + ε * K =
      ∫ w, exp (m + ε) + ε * exp (g w) ∂directions Unit := by
    rw [integral_add j (i.const_mul ε),integral_const,probReal_univ,one_smul,integral_const_mul]
  rw [eq]
  refine (h Q q).trans (integral_mono_ae l (j.add (i.const_mul ε)) ?_)
  filter_upwards [directions_unit Unit] with w hw
  calc
    _ ≤ (exp (2 * (P.eval (w ())).re) + ε) * exp (g w) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [(abs_lt.mp (v w hw)).2]
    _ ≤ _ := by
      rw [add_mul,← exp_add]
      exact add_le_add_left (exp_le_exp.mpr (u w hw)) _

end SphereCalculus
#print axioms SphereCalculus.AnalyticCeiling
#print axioms SphereCalculus.SeriesApprox
#print axioms SphereCalculus.scalar_poly
