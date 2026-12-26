import DifferentialData

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Vanishes (f : FieldSpace D) : Prop :=
  ∀ y, star y ⬝ᵥ y = 1 → f y = 0

def vanishSpace (D : Type) [Fintype D] : Submodule ℝ (FieldSpace D) where
  carrier := {f | Vanishes f}
  add_mem' := by
    intro f g hf hg y h
    change Vanishes f at hf
    change Vanishes g at hg
    simp [hf y h, hg y h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c f hf y h
    change Vanishes f at hf
    simp [hf y h]

def liftedBase (F : E →ₗ[ℝ] FieldSpace D) : E × ↥(vanishSpace D) →ₗ[ℝ] FieldSpace D :=
  (F.comp (LinearMap.fst _ _ _)) + (vanishSpace D).subtype.comp (LinearMap.snd _ _ _)

def liftedTerm (T : E →ₗ[ℝ] FieldSpace D) : E × ↥(vanishSpace D) →ₗ[ℝ] FieldSpace D :=
  T.comp (LinearMap.fst _ _ _)

variable [DecidableEq D]

def lowerOn (x : D → ℂ) (m : ℕ) (F : E →ₗ[ℝ] FieldSpace D) (n : ℕ)
    (y : FieldSpace D) : Prop :=
  ∃ z, ∃ g ∈ wordGrades x m n, Vanishes
    ((((n:ℝ)+1)*((m:ℝ)+n+Fintype.card D)) • y - F z - g)

end SphereMoments
#print axioms SphereMoments.Vanishes
#print axioms SphereMoments.vanishSpace
#print axioms SphereMoments.liftedBase
#print axioms SphereMoments.liftedTerm
#print axioms SphereMoments.lowerOn
