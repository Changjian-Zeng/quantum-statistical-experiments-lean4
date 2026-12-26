import ArcDivide

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory
open scoped Function

variable {L : Type}

theorem arc_keep [Fintype L] (k : PhaseLabel L) (g : Steps k) (p : L → ℝ) (n : ∀ i, 0 ≤ p i) :
    ∃ s : Set (Unit → ℂ), MeasurableSet s ∧ Pieces s ∧
      (∀ i, (directions Unit).real (s ∩ {w | k.pick w = i}) = min (freq k i) (p i)) ∧
      (directions Unit).real s = ∑ i, min (freq k i) (p i) := by
  let _ := directions_prob Unit
  choose t m v a b using fun i => arc_split (k.meas i) (g i)
    (le_min (freq_nn k i) (n i)) (min_le_left _ _)
  have pick (i : L) (w) (h : w ∈ t i) : k.pick w = i := a i h
  have dis : Pairwise (Disjoint on t) := by
    intro i j h
    exact Set.disjoint_left.mpr fun w u v => h ((pick i w u).symm.trans (pick j w v))
  refine ⟨⋃ i, t i, MeasurableSet.iUnion m, pieces_union v, ?_, ?_⟩
  · intro i
    have eq : (⋃ j, t j) ∩ {w | k.pick w = i} = t i := by
      ext w
      constructor
      · rintro ⟨u, v⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp u
        have e : j = i := (pick j w hj).symm.trans v
        exact e ▸ hj
      exact fun h => ⟨Set.mem_iUnion.mpr ⟨i,h⟩, pick i w h⟩
    rw [eq, b i]
  rw [measureReal_iUnion_fintype dis m]
  exact Finset.sum_congr rfl fun i _ => b i

theorem arc_patch (k j : PhaseLabel L) (p : Steps k) (q : Steps j) {s : Set (Unit → ℂ)} (h : MeasurableSet s)
    (g : Pieces s) :
    ∃ i : PhaseLabel L, Steps i ∧ gapMass k i ≤ (directions Unit).real sᶜ ∧
      ∀ l, freq i l = (directions Unit).real (s ∩ {w | k.pick w = l}) +
        (directions Unit).real (sᶜ ∩ {w | j.pick w = l}) := by
  classical
  let _ := directions_prob Unit
  let f := fun w => if w ∈ s then k.pick w else j.pick w
  have eq (l) : {w | f w = l} =
      (s ∩ {w | k.pick w = l}) ∪ (sᶜ ∩ {w | j.pick w = l}) := by
    ext w
    by_cases t : w ∈ s <;> simp [f, t]
  have mf (l) : MeasurableSet {w | f w = l} := by
    rw [eq]
    exact (h.inter (k.meas l)).union (h.compl.inter (j.meas l))
  refine ⟨⟨f,mf⟩, ?_, ?_, ?_⟩
  · intro l
    change Pieces {w | f w = l}
    rw [eq]
    exact (g.inter (p l)).union (g.compl.inter (q l))
  · refine measureReal_mono ?_
    intro w hw u
    exact hw (show k.pick w = f w by simp [f, u])
  intro l
  change (directions Unit).real {w | f w = l} = _
  rw [eq]
  exact measureReal_union (Set.disjoint_left.mpr fun _ a b => b.1 a.1)
    (h.compl.inter (j.meas l))

end CircleRead

#print axioms CircleRead.arc_keep
#print axioms CircleRead.arc_patch

