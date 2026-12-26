import CatalystCenterPetz.CatalystCenterReduction
import MultiHypCatalysis.SynergyPhaseHierarchy

/-! The support of a nonzero word lies in a single active set. A spanning
word therefore rules out any rate gain for faithful injective sources. -/
namespace QuantumSynergy
open CatalystCenterPetz

private theorem kill_word {h d m : ℕ} (K : Experiment h d)
    (D : CatalystCentralDecomp K m) (t : Fin m) (i : Fin h)
    (zero : D.P t * K i = 0) (w : List (Fin h)) (hi : i ∈ w) :
    D.P t * MultiHypCatalysis.matWordProd K w = 0 := by
  induction w with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j w ih =>
    rw [MultiHypCatalysis.matWordProd_cons, ← Matrix.mul_assoc]
    rcases List.mem_cons.mp hi with eq | mem
    · subst j
      rw [zero, Matrix.zero_mul]
    · rw [D.P_comm j t, Matrix.mul_assoc, ih mem, Matrix.mul_zero]

/-- All letters in a nonzero word are active in the same block.
No minimality assumption is required for this implication. -/
theorem word_in_block {h d m : ℕ} (K : Experiment h d) (hk : IsValidExperiment K)
    (D : CatalystCentralDecomp K m) (w : List (Fin h))
    (hne : MultiHypCatalysis.matWordProd K w ≠ 0) :
    ∃ t, ∀ i ∈ w, i ∈ D.activeSet t := by
  have ex : ∃ t, D.P t * MultiHypCatalysis.matWordProd K w ≠ 0 := by
    by_contra! zero
    have total := Finset.sum_eq_zero (s := Finset.univ) (fun t _ => zero t)
    rw [← Matrix.sum_mul, D.P_sum, Matrix.one_mul] at total
    exact hne total
  obtain ⟨t, alive⟩ := ex
  refine ⟨t, fun i hi => (D.mem_activeSet_iff hk t i).mpr ?_⟩
  exact fun zero => alive (kill_word K D t i zero w hi)

theorem walk_to_full {h d : ℕ} (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (w : MultiHypCatalysis.HasSpanningWord K) :
    ∃ t, D.activeSet t = Finset.univ := by
  obtain ⟨word, span, alive⟩ := w
  obtain ⟨t, hit⟩ := word_in_block K hk D.toCentralDecomp word alive
  exact ⟨t, Finset.eq_univ_of_forall (fun i => hit i (span i))⟩

theorem walk_no_gain {h d u v : ℕ} (hv : 0 < v)
    (X : Experiment h u) (hx : IsFaithfulExperiment X) (inj : Function.Injective X)
    (Y : Experiment h v) (hy : IsValidExperiment Y)
    (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (w : MultiHypCatalysis.HasSpanningWord K) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y := by
  obtain ⟨t, full⟩ := walk_to_full K hk D w
  exact no_catalytic_gain_of_full_active_block hv X hx inj Y hy K hk D full

end QuantumSynergy
