import ArcMassSplit

noncomputable section
namespace CircleRead
open MeasureTheory SphereMoments

theorem arc_pure {L : Type} (i : L) : Steps (pureLabel i) := by
  intro j
  by_cases h : i = j
  · simpa [pureLabel,h] using pieces_univ
  · simpa [pureLabel,h] using pieces_empty

theorem arc_divide {L : Type} [Fintype L] [Nonempty L] {s : Set (Unit → ℂ)}
    (h : MeasurableSet s) (g : Pieces s) (p : L → ℝ) (n : ∀ l, 0 ≤ p l)
    (t : ∑ l, p l = (directions Unit).real s) :
    ∃ k : PhaseLabel L, Steps k ∧ ∀ l, (directions Unit).real (s ∩ {w | k.pick w = l}) = p l := by
  classical
  let _ := directions_prob Unit
  have aux (c : Finset L) (e : c.Nonempty) {r : Set (Unit → ℂ)} (m : MeasurableSet r) (z : Pieces r)
      (b : ∑ l ∈ c, p l = (directions Unit).real r) :
      ∃ k : PhaseLabel L, Steps k ∧ (∀ w ∈ r, k.pick w ∈ c) ∧
        ∀ l ∈ c, (directions Unit).real (r ∩ {w | k.pick w = l}) = p l := by
    induction c using Finset.induction_on generalizing r with
    | empty => simp at e
    | @insert i c hi ih =>
      rw [Finset.sum_insert hi] at b
      rcases c.eq_empty_or_nonempty with g | g
      · subst c
        refine ⟨pureLabel i, arc_pure i, by simp [pureLabel], ?_⟩
        simpa [pureLabel] using b.symm
      have l : p i ≤ (directions Unit).real r := by
        rw [← b]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => n j)
      obtain ⟨d, md, ad, sd, ed⟩ := arc_split m z (n i) l
      obtain ⟨k, sk, kr, kp⟩ := ih g (m.diff md) (z.diff ad) (by
        rw [measureReal_sdiff sd md, ed, ← b, add_sub_cancel_left])
      let f := fun w => if w ∈ d then i else k.pick w
      have q (j) : {w | f w = j} = (d ∩ {w | i = j}) ∪ ({w | k.pick w = j} \ d) := by
        ext w
        by_cases a : w ∈ d <;> simp [f,a]
      have mf : ∀ j, MeasurableSet {w | f w = j} := by
        intro j
        rw [q]
        exact (md.inter ((pureLabel i).meas j)).union ((k.meas j).diff md)
      refine ⟨⟨f,mf⟩, ?_, ?_, ?_⟩
      · intro j
        change Pieces {w | f w = j}
        rw [q]
        exact (ad.inter (arc_pure i j)).union ((sk j).diff ad)
      · intro w hw
        change f w ∈ insert i c
        by_cases a : w ∈ d
        · simp [f,a]
        · exact Finset.mem_insert_of_mem (by simpa [f,a] using kr w ⟨hw,a⟩)
      intro j hj
      change (directions Unit).real (r ∩ {w | f w = j}) = p j
      rcases Finset.mem_insert.mp hj with rfl | z
      · rw [← ed]
        congr 1
        ext w
        by_cases a : w ∈ d
        · simp [f,a,sd a]
        · have ne (hw : w ∈ r) : k.pick w ≠ j :=
            fun q => hi (q ▸ kr w ⟨hw,a⟩)
          simpa [f,a] using ne
      · rw [← kp j z]
        congr 1
        ext w
        have ne : i ≠ j := by rintro rfl; contradiction
        by_cases a : w ∈ d <;> simp [f,a,ne]
  obtain ⟨k,sk,_,e⟩ := aux Finset.univ Finset.univ_nonempty h g t
  exact ⟨k, sk, fun l => e l (Finset.mem_univ l)⟩

end CircleRead
#print axioms CircleRead.arc_pure
#print axioms CircleRead.arc_divide
