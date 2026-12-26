import QuantumCommon.RootProfile
import QuantumCommon.EdgeRegionScalar
import QuantumCommon.SingularPair

/-! The endpoints retain exactly the common coordinates. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def pairField (V : Sq I) (a : I → ℝ) : Sq I :=
  V * diagonal (fun i => (a i : ℂ)) * Vᴴ

def operatorPath (V : Sq I) (a b : I → ℝ) (s : ℝ) : Sq I :=
  pairField V (fun i => edgeSeg (a i) (b i) s)

def HasMean (A B : Sq I) (s : ℝ) (M : Sq I) : Prop :=
  ∃ (V : Sq I) (a b : I → ℝ), IsUnit V ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    A = pairField V a ∧ B = pairField V b ∧ M = operatorPath V a b s

end QuantumCommon
