import QuantumCommon.SynthesisCore

/-! Coordinates for the sharp size of a failed pair of support tests. -/
namespace QuantumCommon
open Matrix

abbrev SharpLabels (n : ℕ) := Bool × Option (Fin n)
abbrev SharpOutput (n : ℕ) := Option (Option (Fin n))
abbrev SharpInput (n : ℕ) := Sum Bool (SharpLabels n)

def SharpSide (n : ℕ) (b : Bool) : Set (SharpLabels n) := {i | i.1 = b}

def SharpCross {τ ι : Type} [Fintype ι] (T : τ → Submodule ℂ (ι → ℂ)) (S U : Set τ) : Prop :=
  ∃ v w : ι → ℂ, (∀ i ∈ S, v ∈ T i) ∧ (∀ i ∈ U, w ∈ T i) ∧ star v ⬝ᵥ w ≠ 0

end QuantumCommon
