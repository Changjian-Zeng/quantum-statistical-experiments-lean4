import QuantumSynergy.Classification
import QuantumSynergy.OneShot

namespace QuantumSynergy
open CatalystCenterPetz
variable {h r d : ℕ}

def Passes (K : Experiment h d) : Prop :=
  CatalyticConvertibleWith (taskIn h) (taskOut h) K

theorem pass_iff (hh : 3 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K) :
    Passes K ↔ ¬ CommonEquality K := by
  rw [one_test hh K hk]
  refine ⟨fun hc => ?_, fun hit => hit.1⟩
  obtain ⟨hx,inj,hy⟩ := task_states 0 hh
  exact ⟨hc, single_rate (by omega) _ hx inj _ hy.isValid K hk hc, ordinary_cap hh⟩

theorem pass_iff_missing (hh : 3 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K) :
    Passes K ↔ ¬ MultiHypCatalysis.HasSpanningWord K :=
  (pass_iff hh K hk).trans (not_congr (semantic_iff (by omega) K hk))

theorem pass_iff_rate (hh : 3 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K) :
    Passes K ↔ 1 ≤ catalyticAsymptoticRate (taskIn h) (taskOut h) K := by
  have e := (pass_iff hh K hk).trans (one_test hh K hk)
  refine ⟨fun act => (e.mp act).2.1, fun ge => (pass_iff hh K hk).mpr ?_⟩
  intro same
  obtain ⟨hx,inj,hy⟩ := task_states 0 hh
  unfold taskIn taskOut at ge
  rw [same (by omega) _ hx.isValid (faithful_ranges hx) inj _ hy.isValid] at ge
  have low : ENNReal.ofReal (1/3) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact (not_lt_of_ge (ge.trans (ordinary_cap hh))) low

/-- The family V lists exactly the sets of auxiliaries enabling a single
copy of the fixed conversion, with no quantification over other tasks. -/
def SingleFamily (h : ℕ) (V : Family r) : Prop :=
  ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
    (∀ a, IsPairwiseNonOrthogonal (K a)) ∧
    (∀ D, Passes (MultiHypCatalysis.subsetTensorExp K D) ↔ D ∈ V)

theorem single_iff (hh : 3 ≤ h) (V : Family r) :
    SingleFamily h V ↔ PhysicallyRealized h Vᶜ := by
  constructor
  · rintro ⟨d,K,hn,pass⟩
    refine ⟨d,K,hn,fun D => ?_⟩
    rw [Finset.mem_compl, ← pass D, pass_iff hh _ (tensor_valid K hn D), not_not]
  · rintro ⟨d,K,hn,fail⟩
    refine ⟨d,K,hn,fun D => ?_⟩
    rw [pass_iff hh _ (tensor_valid K hn D), fail D, Finset.mem_compl, not_not]

theorem single_classification (V : Family r) :
    (SingleFamily 3 V ↔ LowerFamily Vᶜ ∧ (facets Vᶜ).card ≤ 3) ∧
    (SingleFamily 4 V ↔ LowerFamily Vᶜ ∧ (facets Vᶜ).card ≤ 24) ∧
    (∀ k, 5 ≤ k → (SingleFamily k V ↔ LowerFamily Vᶜ)) := by
  obtain ⟨_,three,four,many⟩ := physical_classification Vᶜ
  exact ⟨(single_iff (by decide) V).trans three, (single_iff (by decide) V).trans four,
    fun k hk => (single_iff (by omega) V).trans (many k hk)⟩

end QuantumSynergy
