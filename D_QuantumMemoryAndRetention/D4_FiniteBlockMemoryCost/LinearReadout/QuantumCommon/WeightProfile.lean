import QuantumCommon.OrbitFreq

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι : Type} [Fintype ι]

def weightMask (p : ι → ℝ) (Q : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if p i / p j = r then Q i j else 0

def weightProfile (n : ℕ) (r : ℝ) (p : ι → ℝ) (Q T : Matrix ι ι ℂ) : Prop :=
  ∀ (v : ι → ℂ), v ∈ LinearMap.range T.mulVecLin → v ≠ 0 →
    ∀ s : ℝ, (∀ i, v i ≠ 0 → p i = s) →
      ∀ k : ℕ, k ≤ n → ∃ i, p i = s / r ^ k ∧ (Q *ᵥ v) i ≠ 0

def maximalRatio (p : ι → ℝ) (Q : Matrix ι ι ℂ) (r : ℝ) : Prop :=
  (∃ i j, Q i j ≠ 0 ∧ p i / p j = r) ∧
    ∀ i j, Q i j ≠ 0 → p i / p j ≤ r

end QuantumCommon
