import QuantumCommon.ThresholdExact

/-! Sharp local tests with simultaneous source and target row-rank caps.
The source cap only matters at one. Every larger source cap admits the
rank-two obstructions already inside a three-dimensional input space. -/
namespace QuantumCommon
open CatalystCenterPetz

def DoubleRateTest (a b s r k : ℕ) : Prop :=
  ∀ {h : ℕ} (P : Experiment h a) (Q : Experiment h b),
    IsValidExperiment P → IsValidExperiment Q →
    (∀ i, (P i).rank ≤ s) → (∀ i, (Q i).rank ≤ r) →
    (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) →
    0 < unassistedAsymptoticRate P Q

def doubleRateTestSize (a b s r : ℕ) : ℕ :=
  if a ≤ 2 ∨ s ≤ 1 then 2 else max 2 (2 * min (b-1) r)

variable {a b s r k h : ℕ}

theorem ordinary_positive_double_iff {P : Experiment h a} {Q : Experiment h b}
    (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (hs : ∀ i, (P i).rank ≤ s) (hr : ∀ i, (Q i).rank ≤ r) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ doubleRateTestSize a b s r →
        0 < subsetAsymptoticRate T P Q := by
  unfold doubleRateTestSize
  split
  · next hh =>
      rcases hh with ha|hs'
      · exact ordinary_positive_qubit_source_iff hp hq ha
      · exact ordinary_positive_nested_iff hp hq
          (nested_of_line_or_full (fun i => Or.inl ((hs i).trans hs')))
  · exact ordinary_positive_rank_iff hr hp hq

theorem double_rate_test_upper (hk : doubleRateTestSize a b s r ≤ k) :
    DoubleRateTest a b s r k := by
  intro h P Q hp hq hs hr ht
  exact (ordinary_positive_double_iff hp hq hs hr).mpr (fun T hT => ht T (hT.trans hk))

/-- A native pair of experiments witnessing the failure of every strictly
smaller test. The channels on different strict subfamilies can be unrelated. -/
def CriticalRateWitness (a b s r h : ℕ) : Prop :=
  ∃ (P : Experiment h a) (Q : Experiment h b),
    IsValidExperiment P ∧ IsValidExperiment Q ∧
    (∀ i, (P i).rank ≤ s) ∧ (∀ i, (Q i).rank ≤ r) ∧
    unassistedAsymptoticRate P Q = 0 ∧
    ∀ T : Finset (Fin h), T.card < h → 0 < subsetAsymptoticRate T P Q

theorem critical_rate_witness {τ : Type} [Fintype τ]
    {P : τ → Matrix (Fin a) (Fin a) ℂ} {Q : τ → Matrix (Fin b) (Fin b) ℂ}
    (hc : CriticalFamily P Q) (hs : ∀ i, (P i).rank ≤ s)
    (hr : ∀ i, (Q i).rank ≤ r) : CriticalRateWitness a b s r (Fintype.card τ) := by
  classical
  let e := (Fintype.equivFin τ).symm
  let A : Experiment (Fintype.card τ) a := fun i => P (e i)
  let B : Experiment (Fintype.card τ) b := fun i => Q (e i)
  have ha : IsValidExperiment A := (center_valid_iff A).mpr (fun i => hc.1 (e i))
  have hb : IsValidExperiment B := (center_valid_iff B).mpr (fun i => hc.2.1 (e i))
  refine ⟨A,B,ha,hb,fun i => hs (e i),fun i => hr (e i),?_,?_⟩
  · by_contra hn
    obtain ⟨n,hn',Φ,hΦ⟩ := (ordinary_positive_iff ha hb).mp (pos_of_ne_zero hn)
    apply hc.2.2.1
    exact ⟨n,hn',Φ,fun i => by simpa [A,B] using hΦ (e.symm i)⟩
  · intro T hT
    apply (subset_positive_prepared_iff ha hb T).mpr
    let U := T.image e
    have hne : (↑U : Set τ) ≠ Set.univ := by
      intro he
      have heq : U = Finset.univ := Finset.coe_injective (by simpa using he)
      have hcard : U.card ≤ T.card := Finset.card_image_le
      rw [heq,Finset.card_univ] at hcard
      exact hT.not_ge hcard
    obtain ⟨n,hn,Φ,hΦ⟩ := hc.2.2.2 ↑U hne
    exact ⟨n,hn,Φ,fun i => hΦ ⟨e i, Finset.mem_image_of_mem e i.property⟩⟩

theorem double_pair_critical (ha : 0 < a) (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 < r) :
    CriticalRateWitness a b s r 2 := by
  obtain ⟨X,Y,hc,hy⟩ := two_critical (a := 1) (by decide) hb
  let : NeZero b := ⟨by omega⟩
  obtain ⟨X',Y',hc',hx',hy'⟩ :=
    critical_pad hc (Fin.castLEEmb (show 1 ≤ a from ha)) (Function.Embedding.refl _)
  have hx : ∀ i, (X' i).rank ≤ s := by
    intro i
    rw [hx']
    exact (Matrix.rank_le_card_width _).trans (by simpa using (show 1 ≤ s from hs))
  have hq : ∀ i, (Y' i).rank ≤ r := by
    intro i
    rw [hy']
    exact (hy i).trans hr
  simpa using critical_rate_witness hc' hx hq

theorem double_critical (ha : 0 < a) (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 < r) :
    CriticalRateWitness a b s r (doubleRateTestSize a b s r) := by
  have hp := double_pair_critical ha hb hs hr
  unfold doubleRateTestSize
  split
  · exact hp
  · by_cases ht : min (b-1) r ≤ 1
    · rwa [max_eq_left (by omega : 2 * min (b-1) r ≤ 2)]
    let n := min (b-1) r - 1
    obtain ⟨P,Q,hc,hp',hq'⟩ := padded_trit (a := a) (b := b) (n := n)
      (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
    have hs' : ∀ i, (P i).rank ≤ s := fun i => by rw [hp']; omega
    have hr' : ∀ i, (Q i).rank ≤ r := fun i => by rw [hq']; dsimp [n]; omega
    have hh := critical_rate_witness hc hs' hr'
    rw [sharp_labels_card,show 2*(n+1) = max 2 (2 * min (b-1) r) by dsimp [n]; omega] at hh
    exact hh

theorem double_rate_test_iff (ha : 0 < a) (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 < r) :
    DoubleRateTest a b s r k ↔ doubleRateTestSize a b s r ≤ k := by
  refine ⟨fun hu => ?_,double_rate_test_upper⟩
  by_contra! hlt
  obtain ⟨P,Q,hp,hq,hp',hq',hz,hT⟩ := double_critical ha hb hs hr
  exact (hu P Q hp hq hp' hq' (fun T ht => hT T (ht.trans_lt hlt))).ne' hz

theorem least_double_rate_test (ha : 0 < a) (hb : 2 ≤ b) (hs : 0 < s) (hr : 0 < r) :
    IsLeast {k | DoubleRateTest a b s r k} (doubleRateTestSize a b s r) :=
  ⟨double_rate_test_upper le_rfl,fun _ hk => (double_rate_test_iff ha hb hs hr).mp hk⟩

end QuantumCommon
