import QuantumCommon.IndexOrderRate

/-! The extended rate equals the infimum of the two-row rates. This
formulation includes indistinguishable rows and infinite rates. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory CatalystCenterPetz
open scoped ENNReal
set_option maxHeartbeats 450000

private theorem indexOrder_rate_floor {F : ℕ → ℕ → Prop} (h : coveredByStable F) :
    asymptoticRateOf F = sSup (ENNReal.ofReal '' eventualRates F) := by
  apply rate_eq_floor_of_down h.1
  intro n m k hf hk
  obtain ⟨G,hg,he,hs⟩ := h.2 n m hf
  exact hs _ _ (hg.down he hk)

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {X : τ → Sq I} {Y : τ → Sq J}

theorem indexAllPairs_rate_inf (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    asymptoticRateOf (indexAllPairs X Y) =
      ⨅ i, ⨅ j, asymptoticRateOf (indexPairRelation X Y i j) := by
  rw [indexOrder_rate_floor (indexAllPairs_covered hx hy)]
  let v := sSup (ENNReal.ofReal '' eventualRates (indexAllPairs X Y))
  apply le_antisymm
  · refine le_iInf fun i => le_iInf fun j => ?_
    rw [indexOrder_rate_floor (indexPair_covered hx hy i j)]
    apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    exact le_sSup ⟨r,indexAllPairs_rate_restrict hr i j,rfl⟩
  · change _ ≤ v
    by_cases htop : v = ⊤
    · rw [htop]
      exact le_top
    have hu : v.toReal ∈ upperBounds (eventualRates (indexAllPairs X Y)) := by
      intro r hr
      have h : ENNReal.ofReal r ≤ v := le_sSup ⟨r,hr,rfl⟩
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (h.trans_eq (ENNReal.ofReal_toReal htop).symm)
    have : Nonempty τ := by
      by_contra! he
      have h : v.toReal+1 ∈ eventualRates (indexAllPairs X Y) :=
        ⟨by positivity,indexAllPairs_floor_iff.mpr fun i => isEmptyElim i⟩
      exact (lt_add_one _).not_ge (hu h)
    obtain ⟨i,j,hij⟩ := (indexAllPairs_upper_iff hx hy).mp hu
    refine iInf_le_of_le i (iInf_le_of_le j ?_)
    rw [indexOrder_rate_floor (indexPair_covered hx hy i j)]
    apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    exact (ENNReal.ofReal_le_ofReal (hij hr)).trans_eq (ENNReal.ofReal_toReal htop)

end QuantumCommon
