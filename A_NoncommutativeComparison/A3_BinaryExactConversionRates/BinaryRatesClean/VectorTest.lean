import TiltSpace

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable [Fintype D] [DecidableEq D]

def wordVector (x : D → ℂ) (m : ℕ) (u : Fin m → D) : ℂ := ∏ i, x (u i)

def component (G : Sq D) (m : ℕ) (j : (Fin m → D) → ℂ) : ℝ :=
  (star j ⬝ᵥ (tensorPowerMat G m *ᵥ j)).re

def amplitude (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) : ℝ :=
  ‖star j ⬝ᵥ wordVector x m‖ ^ 2

variable [Fintype L]

def AllDegrees (c : L → ℝ) (G : L → Sq D) (x : D → ℂ) (a : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ j, a ^ m * amplitude x m j ≤
    weightFactor c (fun i => component (G i) m j)

def PeakSection (G : L → Sq D) (x : D → ℂ) (p : I → L → ℝ) (h : I → ℝ) : Prop :=
  ∀ (y : L → ℝ) (k : ℝ), (∀ i, k ≤ h i + slope (p i) y) →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∃ j, amplitude x m j = 1 ∧
      ∀ i, component (G i) m j ≤
        (C * ((m : ℝ) + 1) ^ Fintype.card D) * exp (y i - k) ^ m

end CircleLimits
#print axioms CircleLimits.wordVector
#print axioms CircleLimits.component
#print axioms CircleLimits.amplitude
#print axioms CircleLimits.AllDegrees
#print axioms CircleLimits.PeakSection
