import QuantumCommon.RateSup
import ConsecutiveBlocks

namespace CriticalBlockStructure
open QuantumCommon

/-- A feasible positive block dominating all finite slopes, in integer form. -/
def Peak (F : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ F a b ∧ ∀ n m, F n m → a*m ≤ b*n

/-- Finite generation by feasible pairs, expressed through the universal
property of additive closure. -/
def Generated (F : ℕ → ℕ → Prop) : Prop :=
  ∃ L : Finset (ℕ × ℕ), (∀ x ∈ L, F x.1 x.2) ∧
    ∀ H : ℕ → ℕ → Prop, H 0 0 →
      (∀ a b c d, H a b → H c d → H (a+c) (b+d)) →
      (∀ x ∈ L, H x.1 x.2) → ∀ n m, F n m → H n m

end CriticalBlockStructure
