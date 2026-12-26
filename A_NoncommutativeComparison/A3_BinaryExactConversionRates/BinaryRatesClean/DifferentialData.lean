import GreenEnergy
import GradeLower
import TestEstimate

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

structure DifferentialSystem (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ)
    (F T : E →ₗ[ℝ] FieldSpace D) (v : E → C(D → ℂ, D → ℂ))
    (k : E → (Fin m → D) → ℂ) (W : C(D → ℂ, D → ℂ)) (H : (D → ℂ) → Sq D) : Prop where
  base : ∀ j, symmetricWord D m j → wordEval m j ∈ F.range
  lower : ∀ n i j c, descends x m F n (monomialPair m (n+1) i j c)
  firstGrade : ∀ j, symmetricWord D m j → descends x m F 0 (driftEval x m j)
  sym : ∀ z, symmetricWord D m (k z)
  term : ∀ z y, star y ⬝ᵥ y = 1 → T z y = star (W y) ⬝ᵥ v z y
  phase : ∀ y, star y ⬝ᵥ y = 1 → ∀ c : ℂ, ‖c‖ = 1 → W (c • y) = c • W y
  degree : ∀ z y, star y ⬝ᵥ y = 1 → ∀ c : ℂ, ‖c‖ = 1 → v z (c • y) = c^(m+1) • v z y
  fields : ∀ z, ∃ M, ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ w r,
    GreenFields B m t (v z) ((F + t • T) z - wordEval m (k z)) (wordEval m (k z)) M H w r
  dual : ∀ z j, symmetricWord D m j →
    pairing B m ((F + T) z - wordEval m (k z)) (driftEval x m j) =
      dualEnergy B m (v z) (slopeVector x m j)

def SmoothTests (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E)
    (F T : E →ₗ[ℝ] FieldSpace D) (v : E → C(D → ℂ, D → ℂ))
    (k : E → (Fin m → D) → ℂ) (W : C(D → ℂ, D → ℂ)) (H : (D → ℂ) → Sq D),
    DifferentialSystem B x m F T v k W H

end SphereMoments
#print axioms SphereMoments.DifferentialSystem
#print axioms SphereMoments.SmoothTests
