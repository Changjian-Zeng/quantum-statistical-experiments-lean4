import QuantumSynergy.Decision
import QuantumSynergy.Limited
import QuantumSynergy.ZeroSearch

namespace QuantumSynergy
open MultiHypCatalysis

variable {s d : ℕ}

theorem limited_mono {L : Experiment 6 d} {m n : ℕ} (le : m ≤ n)
    (h : Limited L n) : Limited L m := by
  intro j J hj pos valid a b hb X hx he inj Y hy
  exact h J (hj.trans le) pos valid hb X hx he inj Y hy

theorem short_zero_of_difference {L : Experiment 6 d} (hl : IsPairwiseNonOrthogonal L)
    (k : ℕ) (diff : ¬ Limited L k) :
    ∃ w : List (Fin 6), w.length ≤ 6*k ∧ matWordProd L w = 0 := by
  by_contra! h
  exact diff (bounded_future L hl h)

theorem finite_exceptions (A : Finset (Experiment 6 d)) :
    ∃ k, ∀ L ∈ A, RationalGap L → ¬ Limited L k := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert L A _ ih =>
    obtain ⟨k,rest⟩ := ih
    have single : ∃ n, RationalGap L → ¬ Limited L n := by
      by_contra! h
      have all : Future Eq L := all_limited L (fun n => (h n).2)
      exact ((future_sep d).1 L).2 (h 0).1 all
    obtain ⟨n,hn⟩ := single
    refine ⟨n+k, ?_⟩
    intro J hj gap eq
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact hn gap (limited_mono (by omega) eq)
    · exact rest J mem gap (limited_mono (by omega) eq)

/-- Any computable guess for the length of a shortest zero word fails
on a positive instance. The rational realization may vary by input. -/
theorem long_survival (hs : 1 ≤ s) (g : Fin s → WordPair) (hard : ¬ DecidesMembership g)
    (F : Input → CodeTable (Ambient s)) (hf : Computable F)
    (rep : ∀ x, Represents (experimentOfCode (F x)) (catalystOfF2ProdWord hs g (asWord x)))
    (len : Input → ℕ) (hc : Computable len) :
    ∃ x, asWord x ∈ f2ProdSubgroup g ∧ ∀ w : List (Fin 6),
      w.length ≤ len x → matWordProd (experimentOfCode (F x)) w ≠ 0 := by
  by_contra! small
  obtain ⟨p,pr,spec⟩ := zero_search (Ambient s)
  apply hard
  refine ⟨fun x => p (F x) (len x), pr.to_comp.comp hf hc, fun x => ?_⟩
  rw [spec]
  refine ⟨?_,small x⟩
  rintro ⟨w,_,zero⟩
  by_contra h
  have live := ((six_hyp_universal_catalysis_undecidability_reduction hs g).2.1
    (asWord x) h).1 w
  exact ((rep x).2.2 w).mpr live zero

/-- For any computable bound on encoded tables, even outside any finite
collection of physical experiments, all small valid partners can preserve
every permitted rate while a larger rational partner yields a strict gap. -/
theorem unbounded_partners (hs : 1 ≤ s) (g : Fin s → WordPair)
    (hard : ¬ DecidesMembership g) (B : CodeTable (Ambient s) → ℕ) (hb : Computable B)
    (A : Finset (Experiment 6 (Ambient s))) :
    ∃ T : CodeTable (Ambient s), experimentOfCode T ∉ A ∧
      IsPairwiseNonOrthogonal (experimentOfCode T) ∧ CommonEquality (experimentOfCode T) ∧
      Limited (experimentOfCode T) (B T) ∧ RationalGap (experimentOfCode T) := by
  obtain ⟨k,block⟩ := finite_exceptions A
  obtain ⟨F,hf,rep⟩ := effective_tables hs g
  have c : Computable (fun x => 6 * (k + B (F x))) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 6)
      (Primrec.nat_add.to_comp.comp (Computable.const k) (hb.comp hf))
  obtain ⟨x,mem,nz⟩ := long_survival hs g hard F hf rep _ c
  have gap := rational_gap hs g _ _ (rep x) mem
  have all : Limited (experimentOfCode (F x)) (k + B (F x)) :=
    bounded_future _ (rep x).2.1 nz
  exact ⟨F x,fun bad => block _ bad gap (limited_mono (by omega) all),
    (rep x).2.1,(inert_transfer hs g _ _ (rep x)).1,limited_mono (by omega) all,gap⟩

end QuantumSynergy
