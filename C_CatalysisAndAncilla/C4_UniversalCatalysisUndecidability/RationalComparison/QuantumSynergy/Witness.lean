import QuantumSynergy.Operational
import QuantumSynergy.TaskStates
import QuantumSynergy.TaskBound
import QuantumSynergy.TaskProper

namespace QuantumSynergy
open CatalystCenterPetz
open scoped ENNReal

variable {h d : ℕ}

theorem ordinary_cap (hh : 3 ≤ h) :
    unassistedAsymptoticRate (taskIn h) (taskOut h) ≤ ENNReal.ofReal (1/3) := by
  obtain ⟨hs,hl,ip,op⟩ := task_parameters 0 hh
  exact rate_cap _ _ (fun hn hc => task_bound 0 hh hs hl ip op hn hc)

def Detected (K : Experiment h d) : Prop :=
  CatalyticConvertibleWith (taskIn h) (taskOut h) K ∧
  1 ≤ catalyticAsymptoticRate (taskIn h) (taskOut h) K ∧
  unassistedAsymptoticRate (taskIn h) (taskOut h) ≤ ENNReal.ofReal (1/3)

theorem gap (hh : 3 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K)
    (hw : ¬ MultiHypCatalysis.HasSpanningWord K) : Detected K := by
  obtain ⟨hx,inj,hy⟩ := task_states 0 hh
  have cert := missing_gain (by omega : 0 < h) _ hx inj _ hy.isValid (task_proper 0 hh) K hk hw
  exact ⟨cert.1, cert.2, ordinary_cap hh⟩

theorem detection_excludes (hh : 3 ≤ h) (K : Experiment h d) (hit : Detected K) :
    ¬ UniversalEquality K := by
  intro eq
  obtain ⟨hx,inj,hy⟩ := task_states 0 hh
  have e := eq (by omega : 0 < h) _ hx inj _ hy.isValid
  have ha := hit.2.1
  unfold taskIn taskOut at ha
  rw [e] at ha
  have low : ENNReal.ofReal (1/3) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact (not_lt_of_ge (ha.trans hit.2.2)) low

theorem semantic_iff (hh : 2 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K) :
    CommonEquality K ↔ MultiHypCatalysis.HasSpanningWord K := by
  rw [common_iff_faithful (by omega) K]
  refine ⟨fun eq => ?_, walk_universal K hk⟩
  by_cases h2 : h = 2
  · subst h
    exact binary_walk K hk
  · have h3 : 3 ≤ h := by omega
    by_contra bad
    exact detection_excludes h3 K (gap h3 K hk bad) eq

theorem one_test (hh : 3 ≤ h) (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K) :
    ¬ CommonEquality K ↔ Detected K := by
  constructor
  · intro bad
    exact gap hh K hk (fun w => bad ((semantic_iff (by omega) K hk).mpr w))
  · intro hit eq
    exact detection_excludes hh K hit ((common_iff_faithful (by omega) K).mp eq)

end QuantumSynergy
