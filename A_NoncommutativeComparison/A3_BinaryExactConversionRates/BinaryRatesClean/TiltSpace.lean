import PureGrid

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

def upperSetOf (p : I → L → ℝ) (h : I → ℝ) : Set ((L → ℝ) × ℝ) :=
  {z | ∃ i, p i = z.1 ∧ h i ≤ z.2}

def Mixes (p : I → L → ℝ) (h : I → ℝ) : Prop :=
  ∀ i j, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ k, p k = a • p i + b • p j ∧ h k ≤ a * h i + b * h j + ε

def Adjusts (p : I → L → ℝ) (h : I → ℝ) (w : L → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set (L → ℝ), IsOpen U ∧ w ∈ U ∧
    ∀ i, p i ∈ U → ∃ j, p j = w ∧ h j ≤ h i + ε

def slope (x y : L → ℝ) [Fintype L] : ℝ := ∑ i, x i * y i

def NoGap (p : I → L → ℝ) (h : I → ℝ) (w : L → ℝ) [Fintype L] (r : ℝ) : Prop :=
  ∀ (y : L → ℝ) (k : ℝ), (∀ i, k ≤ h i + slope (p i) y) → k ≤ r + slope w y

end CircleLimits
#print axioms CircleLimits.upperSetOf
#print axioms CircleLimits.Mixes
#print axioms CircleLimits.Adjusts
#print axioms CircleLimits.slope
#print axioms CircleLimits.NoGap
