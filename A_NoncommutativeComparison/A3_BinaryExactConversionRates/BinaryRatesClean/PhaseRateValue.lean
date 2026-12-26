import PhaseRateRatios

noncomputable section
namespace ArcRates
open QuantumCommon

theorem extended_of_limit {F : ℕ → ℕ → Prop} {R : ℝ}
    (s : BlockStable F) (h : IsLUB (eventualRates F) R) :
    CatalystCenterPetz.asymptoticRateOf F = ENNReal.ofReal R := by
  have eq : upperBounds (eventualRates F) = upperBounds ({R} : Set ℝ) := by
    ext y
    constructor
    · intro hy x hx
      have e : x = R := hx
      exact e.trans_le (h.2 hy)
    · intro hy x hx
      exact (h.1 hx).trans (hy (Set.mem_singleton R))
  rw [rate_eq_floor s,ofReal_sup_eq_of_upper_eq eq,Set.image_singleton,sSup_singleton]

end ArcRates
#print axioms ArcRates.extended_of_limit