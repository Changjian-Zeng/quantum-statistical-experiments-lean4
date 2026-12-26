import QuantumCommon.AdaptivePath
import QuantumCommon.AdaptiveWalk

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem adaptive_allocation (C : ℕ → ℂ) {n k : ℕ} (hk : k ≤ n) (h0 : C 0 = 0) :
    ∃ r : ℕ → ℝ, (∀ i, i < n → 0 ≤ r i) ∧
      (∀ i, i < n → r i ≤ 2 * ‖C (i+1) - C i‖) ∧
      (∑ i ∈ Finset.range n, r i) = ‖C n‖ ∧
      (∀ i, i ≤ k → ‖C n‖ * (∑ a ∈ Finset.range i, r a) ≤ 2 * ‖C i‖^2) ∧
      (∀ i, k ≤ i → i ≤ n →
        ‖C n‖ * (∑ a ∈ Finset.Ico i n, r a) ≤ 2 * ‖C n - C i‖^2) := by
  obtain ⟨S,a,b,c,d,e⟩ := adaptive_path C hk h0
  exact adaptive_walk C S hk a b c d e

end QuantumCommon
