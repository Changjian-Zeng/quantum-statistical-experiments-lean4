import WedgeTrace

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

theorem sorted_index {D : Type} [Fintype D] (x : D → ℝ) :
    ∃ e : Fin (Fintype.card D) ≃ D, Antitone (fun i => x (e i)) := by
  let e := (Fintype.equivFin D).symm
  let z := fun i => -(x (e i))
  refine ⟨(Tuple.sort z).trans e, ?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort z hij)

theorem positive_powers_unique {D E : Type} [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] {x : D → ℝ} {y : E → ℝ}
    (hc : Fintype.card D = Fintype.card E) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (h : ∀ n : ℕ, ∑ i, (x i : ℂ)^(n+1) = ∑ i, (y i : ℂ)^(n+1)) :
    ∃ e : D ≃ E, ∀ i, x i = y (e i) := by
  let e := Fintype.equivOfCardEq hc
  have hy : ∀ i, 0 < y (e i) := fun i => py (e i)
  obtain ⟨f, hf⟩ := powers_unique px hy (fun n =>
    (h n).trans (e.sum_comp (fun i => (y i : ℂ)^(n+1))).symm)
  exact ⟨f.trans e, hf⟩

end ExteriorPowers

#print axioms ExteriorPowers.sorted_index
#print axioms ExteriorPowers.positive_powers_unique
