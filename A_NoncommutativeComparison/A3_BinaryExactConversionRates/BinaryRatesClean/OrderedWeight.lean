import SumLog
import WedgePeak
import SortedIndex

noncomputable section
namespace ExteriorPowers
open SingleSign

theorem ordered_weight {D : Type} [Fintype D] [DecidableEq D] {x : D → ℝ}
    (px : ∀ i, 0 < x i) {q : ℝ} (hq : 0 < q) :
    ∃ y : Fin (Fintype.card D) → ℝ, (∀ i, 0 < y i) ∧ Antitone y ∧
      (∑ i, y i) = ∑ i, x i ^ q ∧
      ∀ k (hk : k ≤ Fintype.card D) [Nonempty (WedgeIndex D k)],
        initial y k hk = (peak (wedgeList x k)) ^ q := by
  obtain ⟨e, m⟩ := sorted_index x
  refine ⟨fun i => x (e i) ^ q, fun i => Real.rpow_pos_of_pos (px (e i)) q, ?_,
    e.sum_comp (fun i => x i ^ q), ?_⟩
  · intro i j hij
    exact Real.rpow_le_rpow (px (e j)).le (m hij) hq.le
  · intro k hk _
    rw [initial, wedge_peak px e m hk]
    have prod (s : Finset (Fin k)) :
        (∏ i ∈ s, x (e (Fin.castLE hk i)) ^ q) =
          (∏ i ∈ s, x (e (Fin.castLE hk i))) ^ q := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
          Real.mul_rpow (px _).le (Finset.prod_nonneg (fun _ _ => (px _).le))]
    exact prod Finset.univ

end ExteriorPowers
#print axioms ExteriorPowers.ordered_weight
