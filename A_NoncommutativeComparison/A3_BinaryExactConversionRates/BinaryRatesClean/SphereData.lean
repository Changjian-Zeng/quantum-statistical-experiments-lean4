import RayTransfer
import DirectionBox
import IntegralTilt

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open MeasureTheory
variable [Fintype D] [DecidableEq D] 

def quad (A : Sq D) (z : D → ℂ) : ℝ := (star z ⬝ᵥ (A *ᵥ z)).re

def density (A : Sq D) (z : D → ℂ) : ℝ :=
  A.det.re / (quad A z) ^ Fintype.card D

def ellipsoid (A : Sq D) (m : ℕ) (j : (Fin m → D) → ℂ) (z : D → ℂ) : ℝ :=
  amplitude z m j / (quad A z) ^ m * density A z

def symmetricWord (D : Type) [Fintype D] [DecidableEq D] (m : ℕ)
    (j : (Fin m → D) → ℂ) : Prop :=
  ∃ v, j = symColumn D m *ᵥ v

def sizeAt (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) : ℝ :=
  (Fintype.card (↥(typeSet D m)) : ℝ)

structure SphereLaw (μ : Measure (D → ℂ)) : Prop where
  unit : ∀ᵐ z ∂μ, star z ⬝ᵥ z = 1
  moment : ∀ (A : Sq D), A.PosDef → ∀ m, 0 < m → ∀ j, symmetricWord D m j →
    Integrable (ellipsoid A m j) μ ∧
      component A⁻¹ m j = sizeAt D m * ∫ z, ellipsoid A m j z ∂μ

variable [Fintype L]

def envelope (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) (W : Packet L)
    (y : L → ℝ) (z : W.D → ℂ) : ℝ :=
  sInf (Set.range fun i => exp (slope (p i) y) * inverseForm (N i W) z)

def lengthPeak (μ : Measure (D → ℂ)) (b : (D → ℂ) → ℝ) (x : D → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ j, symmetricWord D m j ∧ amplitude x m j = 1 ∧
    Integrable (fun z => amplitude z m j / b z ^ m) μ ∧
      (∫ z, amplitude z m j / b z ^ m ∂μ) ≤ (b x ^ m)⁻¹

end CircleLimits
#print axioms CircleLimits.quad
#print axioms CircleLimits.density
#print axioms CircleLimits.ellipsoid
#print axioms CircleLimits.symmetricWord
#print axioms CircleLimits.sizeAt
#print axioms CircleLimits.SphereLaw
#print axioms CircleLimits.envelope
#print axioms CircleLimits.lengthPeak
