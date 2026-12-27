import NxRotBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}

def Step : Prop :=
  ∀ (U Q T : Type) [Fintype U] [Fintype Q] [Fintype T] [DecidableEq U]
    [DecidableEq Q] [DecidableEq T] [Nonempty T] (u : U) (W : T → Sq (U ⊕ Q)),
    HighPair (FloorP U Q) W →
    (∀ x, (∀ i, W i *ᵥ x = x) → FloorP U Q *ᵥ x = x) →
    (∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ τ*n →
      HighChild W n l ⌊r*n⌋₊) →
    ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
      RotAt u W m l ⌊ρ*m⌋₊

end NoncommutingTargetRates
