import QuantumCommon.CenterPairs
import QuantumCommon.CenterWords

namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d e : ℕ} {K : Experiment h d} {L : Experiment h e}
    {X : Experiment h a} {Y : Experiment h b}

/-- A finite predicate on the original catalyst matrices. Subtraction
truncates at zero, so overlapping ranks may require only the empty word. -/
def ShortLink (K : Experiment h d) (i j : Fin h) : Prop :=
  ∃ w : List (Fin h), w.length ≤ d + 1 - ((K i).rank + (K j).rank) ∧
    K i * (w.map K).prod * K j ≠ 0

theorem short_link_iff (hk : IsValidExperiment K) (i j : Fin h) :
    ShortLink K i j ↔ CoupledRows K i j :=
  (center_short_word hk i j).symm

theorem fixed_positive_iff_short_pairs (hb : 0 < b) (hd : 0 < d)
    (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    0 < catalyticAsymptoticRate X Y K ↔
      ∀ i j, ShortLink K i j → 0 < subsetAsymptoticRate {i,j} X Y := by
  simp only [shared_pair_criterion hb hd hx he hy hk,short_link_iff hk]

theorem fixed_zero_iff_short_pair (hb : 0 < b) (hd : 0 < d)
    (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    catalyticAsymptoticRate X Y K = 0 ↔
      ∃ i j, ShortLink K i j ∧ subsetAsymptoticRate {i,j} X Y = 0 := by
  simpa only [not_forall,not_imp,exists_prop,nonpos_iff_eq_zero,not_lt]
    using not_congr (fixed_positive_iff_short_pairs hb hd hx he hy hk)

theorem dominates_iff_short_links (hd : 0 < d) (he : 0 < e)
    (hk : IsValidExperiment K) (hl : IsValidExperiment L) :
    PositiveDominates L K ↔ ∀ i j, ShortLink L i j → ShortLink K i j := by
  simp only [dominates_iff_coupled hd he hk hl,short_link_iff hk,short_link_iff hl]

theorem dominates_iff_probes (hd : 0 < d) (he : 0 < e)
    (hk : IsValidExperiment K) (hl : IsValidExperiment L) :
    PositiveDominates L K ↔ ∀ i j : Fin h, i ≠ j →
      0 < catalyticAsymptoticRate (probeSource i j) (probeTarget i) K →
      0 < catalyticAsymptoticRate (probeSource i j) (probeTarget i) L := by
  constructor
  · intro tr i j _
    exact tr (by decide) _ _ (probe_source_valid i j)
      (probe_target_valid i) (fun _ _ => by simp only [probeSource,full_flag_top])
  · intro u
    obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
    obtain ⟨E⟩ := exists_minimalCatalystCentralDecomp he L
    apply (dominates_iff_coactive hk hl D E).mpr
    intro i j e
    by_cases hij : i = j
    · subst j
      exact coactive_diag hk D i
    by_contra hn
    exact (probe_exact hl E hij).mp (u i j hij ((probe_exact hk D hij).mpr hn)) e

end QuantumCommon
