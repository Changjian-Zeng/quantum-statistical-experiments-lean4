import TestForms
import EnergyCompare
import PowerUniform
import SlopeDual

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]
variable {B : (D → ℂ) → ℝ} {x : D → ℂ} {m : ℕ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {F T : E →ₗ[ℝ] FieldSpace D} {V : ℕ → Submodule ℝ (FieldSpace D)}
variable {v : E → C(D → ℂ, D → ℂ)} {k : E → (Fin m → D) → ℂ}

theorem test_approximation (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : TestForms B x m F T V v k) {j} (hj : symmetricWord D m j)
    (ε : ℝ) (e : 0 < ε) : ∃ z, mass B m (driftEval x m j - (F + T) z) < ε := by
  obtain ⟨r,r0,g⟩ := power_uniform b p m
  obtain ⟨C,c,d⟩ := a.bounded
  refine polynomial_range b p a.filtered (C := C*r*r) (by positivity) ?_ (a.target j hj) ε e
  intro t ht z
  obtain ⟨o,l⟩ := a.split t ht z
  simpa only [sub_add_cancel] using
    energy_compare b p (power_cont b ht.1) (power_pos p t) r0 (g t ht) c (d z) l o

theorem static_of_tests (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (a : TestForms B x m F T V v k) :
    StaticBound B x m := by
  apply static_approx b p u hm
  intro j hj ε e
  obtain ⟨z,r⟩ := test_approximation b p a hj ε e
  have y := a.split 1 (by simp) z
  simp only [Real.rpow_one, one_smul] at y
  have w := slope_dual b p u m j (v z)
  rw [← a.dual z j hj] at w
  have l := mass_distance b p y.1 (w.trans (add_le_add_left y.2 _))
  rw [sub_add_cancel] at l
  exact ⟨k z, a.sym z, l.trans (by gcongr)⟩

end SphereMoments
#print axioms SphereMoments.test_approximation
#print axioms SphereMoments.static_of_tests
