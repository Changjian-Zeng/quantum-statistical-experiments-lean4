import BothConclusion
import QuantumCommon.BestLimit

noncomputable section
namespace SlopeForms
open QuantumCommon Filter Topology

theorem strict_limit {F : ℕ → ℕ → Prop} {R : ℝ}
    (h : BlockStable F) (hr : 0 ≤ R) (b : R ∈ upperBounds (blockSlopes F))
    (p : ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor F r) :
    IsLUB (blockSlopes F) R ∧ IsLUB (eventualRates F) R ∧
      Tendsto (QRate.best F) atTop (𝓝 R) := by
  have v : IsLUB (blockSlopes F) R :=
    (block_limit_iff h).mpr ⟨hr, p, fun _ lt r => lt.not_ge (eventual_le_block_bound b r)⟩
  refine ⟨v, (block_lub_iff h).mp v, ?_⟩
  have e := v.csSup_eq ⟨_, 1, 0, by decide, h.empty 1, rfl⟩
  rw [← e]
  exact best_tendsto h ⟨R, b⟩

end SlopeForms
#print axioms SlopeForms.strict_limit
