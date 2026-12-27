import AcoTComponents

namespace ArithmeticCriticalObstruction
open Set Filter Topology

variable {ι : Type} [Fintype ι]

theorem sign_stable (P : Polynomial ℝ) {x : ℝ} (h : x ∉ P.roots) :
    ∀ᶠ y in 𝓝 x, SignType.sign (P.eval y) = SignType.sign (P.eval x) := by
  by_cases he : P = 0
  · simp [he]
  have hn : P.eval x ≠ 0 := fun hz => h ((Polynomial.mem_roots he).mpr hz)
  rcases lt_or_gt_of_ne hn with hl|hr
  · filter_upwards [P.continuous.continuousAt.eventually (gt_mem_nhds hl)] with y hy
    exact (sign_neg hy).trans (sign_neg hl).symm
  filter_upwards [P.continuous.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  exact (sign_pos hy).trans (sign_pos hr).symm

theorem slice_mark_root {q : ℕ} (hq : 3 ≤ q) (P : ι → Polynomial ℝ)
    (f : (ι → SignType) → Prop)
    (ha : SliceCorrect (sliceBase q) {y | f (fun i => SignType.sign ((P i).eval y))})
    {x : ℝ} (hx : x ∈ sliceMarks q) : ∃ i, x ∈ (P i).roots := by
  by_contra! h
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, SignType.sign ((P i).eval y) =
      SignType.sign ((P i).eval x) := Filter.eventually_all.mpr (fun i => sign_stable _ (h i))
  obtain ⟨b,hb,_,ho,hn⟩ := (rejection_sides (slice_mark hq hx).1 hs).1
  apply hn
  apply (ha b ho).mp
  have he : (fun i => SignType.sign ((P i).eval (b:ℝ))) =
      (fun i => SignType.sign ((P i).eval x)) := funext hb
  change f _
  rw [he]
  exact slice_marks_mem hq ha hx

theorem slice_degree_bound {q : ℕ} (hq : 3 ≤ q) (P : ι → Polynomial ℝ)
    (f : (ι → SignType) → Prop)
    (ha : SliceCorrect (sliceBase q) {y | f (fun i => SignType.sign ((P i).eval y))}) :
    sliceCount q ≤ ∑ i, (P i).natDegree := by
  classical
  let S := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have h : sliceMarks q ⊆ S := by
    intro x hx
    obtain ⟨i,hi⟩ := slice_mark_root hq P f ha hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr hi⟩
  rw [← slice_marks_card hq]
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le (P i).roots).trans
    (Polynomial.card_roots' (P i)))

theorem no_uniform_components (N : ℕ) :
    ∃ u : ℚ, (2:ℝ) < u ∧ (u:ℝ) < 3 ∧ ∀ A : Set ℝ, SliceCorrect u A →
      Nonempty (Fin (N+1) ↪ ConnectedComponents A) := by
  obtain ⟨q,hq,hc⟩ := slice_count_unbounded N
  obtain ⟨u,hu⟩ := slice_rational q
  refine ⟨u,?_,?_,?_⟩
  · rw [hu]; exact (slice_bounds hq).1
  · rw [hu]; exact (slice_bounds hq).2
  rw [hu]
  intro A ha
  obtain ⟨e⟩ := slice_components hq ha
  exact ⟨(Fin.castLEEmb hc).trans e⟩

end ArithmeticCriticalObstruction

