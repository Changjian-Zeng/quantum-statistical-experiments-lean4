import ArcKeep

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory

variable {L : Type} [Fintype L]

theorem arc_correct (k : PhaseLabel L) (h : Steps k) (p : L → ℝ) (n : ∀ i, 0 ≤ p i) (t : ∑ i, p i = 1) :
    ∃ j, Steps j ∧ freq j = p ∧ gapMass k j ≤ Fintype.card L * dist (freq k) p := by
  let _ := directions_prob Unit
  have : Nonempty L := ⟨k.pick 0⟩
  obtain ⟨s,m,gs,r,z⟩ := arc_keep k h p n
  have c : (directions Unit).real sᶜ = ∑ i, (p i - min (freq k i) (p i)) := by
    rw [measureReal_compl m,probReal_univ,z,Finset.sum_sub_distrib,t]
  obtain ⟨j,sj,e⟩ := arc_divide m.compl gs.compl _ (fun i => sub_nonneg.mpr (min_le_right _ _)) c.symm
  obtain ⟨g,sg,a,b⟩ := arc_patch k j h sj m gs
  refine ⟨g,sg,funext fun i => ?_,a.trans ?_⟩
  · rw [b,r,e]
    ring
  rw [c]
  calc
    _ ≤ ∑ _i : L, dist (freq k) p := by
      apply Finset.sum_le_sum
      intro i _
      have v := dist_le_pi_dist (freq k) p i
      rw [Real.dist_eq] at v
      rcases min_choice (freq k i) (p i) with h|h <;> rw [h]
      · linarith [(abs_le.mp v).1]
      · simp
    _ = _ := by simp

end CircleRead
#print axioms CircleRead.arc_correct
