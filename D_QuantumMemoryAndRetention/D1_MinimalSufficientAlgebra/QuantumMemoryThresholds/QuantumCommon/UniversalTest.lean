import QuantumCommon.SharpFamilies
import QuantumCommon.SignedQubit
import QuantumCommon.SignedPair

/-! How many hypotheses have to be retained to test positivity? -/
namespace QuantumCommon
open CatalystCenterPetz

/-- At fixed source and target dimensions and a target row rank cap, tests
may choose their own block lengths and channels for each subexperiment. -/
def UniversalRateTest (a b r k : ℕ) : Prop :=
  ∀ {h : ℕ} (P : Experiment h a) (Q : Experiment h b),
    IsValidExperiment P → IsValidExperiment Q → (∀ i, (Q i).rank ≤ r) →
    (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) →
    0 < unassistedAsymptoticRate P Q

def rateTestSize (a b r : ℕ) : ℕ :=
  if a ≤ 2 then 2 else max 2 (2 * min (b-1) r)

variable {a b r k : ℕ}

theorem rate_test_upper (hk : rateTestSize a b r ≤ k) : UniversalRateTest a b r k := by
  intro h P Q hp hq hr ht
  unfold rateTestSize at hk
  split at hk
  · next ha =>
      exact (ordinary_positive_qubit_source_iff hp hq ha).mpr
        (fun T hT => ht T (hT.trans hk))
  · exact (ordinary_positive_rank_iff hr hp hq).mpr (fun T hT => ht T (hT.trans hk))

/-- Transport an arbitrary finite critical family to the native finite-index rate. -/
theorem critical_lower {τ : Type} [Fintype τ]
    {P : τ → Matrix (Fin a) (Fin a) ℂ} {Q : τ → Matrix (Fin b) (Fin b) ℂ}
    (hc : CriticalFamily P Q) (hr : ∀ i, (Q i).rank ≤ r)
    (hu : UniversalRateTest a b r k) : Fintype.card τ ≤ k := by
  classical
  by_contra! hlt
  let e := (Fintype.equivFin τ).symm
  let A : Experiment (Fintype.card τ) a := fun i => P (e i)
  let B : Experiment (Fintype.card τ) b := fun i => Q (e i)
  have ha : IsValidExperiment A := (center_valid_iff A).mpr (fun i => hc.1 (e i))
  have hb : IsValidExperiment B := (center_valid_iff B).mpr (fun i => hc.2.1 (e i))
  have hpos : 0 < unassistedAsymptoticRate A B := by
    apply hu A B ha hb (fun i => hr (e i))
    intro T hT
    apply (subset_positive_prepared_iff ha hb T).mpr
    let U := T.image e
    have hne : (↑U : Set τ) ≠ Set.univ := by
      intro he
      have heq : U = Finset.univ := Finset.coe_injective (by simpa using he)
      have hcard : U.card ≤ T.card := Finset.card_image_le
      rw [heq,Finset.card_univ] at hcard
      exact hlt.not_ge (hcard.trans hT)
    obtain ⟨n,hn,Φ,hΦ⟩ := hc.2.2.2 ↑U hne
    exact ⟨n,hn,Φ,fun i => hΦ ⟨e i, Finset.mem_image_of_mem e i.property⟩⟩
  obtain ⟨n,hn,Φ,hΦ⟩ := (ordinary_positive_iff ha hb).mp hpos
  apply hc.2.2.1
  exact ⟨n,hn,Φ,fun i => by simpa [A,B] using hΦ (e.symm i)⟩

theorem pair_lower (ha : 0 < a) (hb : 2 ≤ b) (hr : 0 < r)
    (hu : UniversalRateTest a b r k) : 2 ≤ k := by
  obtain ⟨P,Q,hc,hq⟩ := two_critical ha hb
  simpa using critical_lower hc (fun i => (hq i).trans hr) hu

end QuantumCommon
