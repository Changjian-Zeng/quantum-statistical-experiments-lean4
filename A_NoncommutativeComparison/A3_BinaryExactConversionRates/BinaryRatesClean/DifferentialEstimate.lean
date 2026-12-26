import DifferentialData
import AverageUniform
import AverageGrade
import CoefficientBound

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D]
variable {B : (D → ℂ) → ℝ} {x : D → ℂ} {m : ℕ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {F T : E →ₗ[ℝ] FieldSpace D}
variable {v : E → C(D → ℂ, D → ℂ)} {k : E → (Fin m → D) → ℂ}

variable {W : C(D → ℂ, D → ℂ)} {H : (D → ℂ) → Sq D}

variable [Nonempty D]

theorem filtered_of_phase (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : DifferentialSystem B x m F T v k W H) :
    FilteredRange B m F T (wordGrades x m) := by
  refine grade_uniform b p (grade_base x a.base) (grade_lower a.lower a.firstGrade) ?_
  intro z δ d
  have h := coefficient_phase (a.term z) a.phase (a.degree z)
  obtain ⟨n,hn,i⟩ := average_uniform h δ d
  obtain ⟨g,hg,eq⟩ := average_grade x m hn (T z)
  exact ⟨n,g,hg,fun y u => by rw [eq, norm_sub_rev]; exact i y u⟩

theorem tests_of_differential (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : DifferentialSystem B x m F T v k W H) :
    TestForms B x m F T (wordGrades x m) v k := by
  refine ⟨filtered_of_phase b p a, word_target x m, a.sym, ?_, ?_, a.dual⟩
  · obtain ⟨C,c,l⟩ := coefficient_bound b p m W
    exact ⟨C,c,fun z => l _ _ (a.term z)⟩
  · intro t ht z
    obtain ⟨M,h⟩ := a.fields z
    obtain ⟨w,r,a'⟩ := h t ht
    exact green_energy b p ht a'

theorem static_of_smooth (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (h : SmoothTests B x m) : StaticBound B x m := by
  obtain ⟨E,i,j,F,T,v,k,W,H,a⟩ := h
  exact static_of_tests b p u hm (tests_of_differential b p a)

def SmoothApprox (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) : Prop :=
  ∀ r : ℝ, 1 < r → ∃ A : (D → ℂ) → ℝ, Continuous A ∧
    (∀ z, star z ⬝ᵥ z = 1 → 0 < A z) ∧ WeightClose B A m r ∧ SmoothTests A x m

theorem static_of_approx (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) (h : SmoothApprox B x m) : StaticBound B x m := by
  apply static_closure b p u hm
  intro r hr
  obtain ⟨A,c,l,e,g⟩ := h r hr
  exact ⟨A,c,l,e,static_of_smooth c l u hm g⟩

end SphereMoments
#print axioms SphereMoments.filtered_of_phase
#print axioms SphereMoments.tests_of_differential
#print axioms SphereMoments.static_of_smooth
#print axioms SphereMoments.SmoothApprox
#print axioms SphereMoments.static_of_approx
