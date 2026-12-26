import ArcPieces

noncomputable section
namespace CircleRead
open MeasureTheory SphereCalculus SphereMoments Filter Topology

theorem arc_split {s : Set (Unit → ℂ)} (h : MeasurableSet s) (g : Pieces s) {a : ℝ}
    (p : 0 ≤ a) (q : a ≤ (directions Unit).real s) :
    ∃ t : Set (Unit → ℂ), MeasurableSet t ∧ Pieces t ∧ t ⊆ s ∧ (directions Unit).real t = a := by
  let _ := directions_prob Unit
  let A := fun t : ℝ => s ∩ {w : Unit → ℂ | Complex.arg (w ()) ≤ t}
  have m (t) : MeasurableSet (A t) :=
    h.inter (measurableSet_le (Complex.measurable_arg.comp (measurable_pi_apply ()))
      measurable_const)
  let F := fun t => (A t).indicator (fun _ => (1 : ℝ))
  have i (t) : (∫ w, F t w ∂directions Unit) = (directions Unit).real (A t) := by
    unfold F
    rw [integral_indicator (m t), setIntegral_const, smul_eq_mul, mul_one]
  have c : Continuous (fun t => ∫ w, F t w ∂directions Unit) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine continuousAt_of_dominated (F := F) (bound := fun _ => 1)
      (.of_forall fun r => (measurable_const.indicator (m r)).aestronglyMeasurable)
      (.of_forall fun r => .of_forall fun w => ?_) (integrable_const _) ?_
    · by_cases l : w ∈ A r <;> simp [F, l]
    filter_upwards [phase_ae t] with w e
    rcases e.lt_or_gt with l | l
    · refine (continuousAt_const (y := s.indicator (fun _ => (1 : ℝ)) w)).congr ?_
      filter_upwards [lt_mem_nhds l] with r hr
      by_cases k : w ∈ s
      · simp [F, k, show w ∈ A r from ⟨k,hr.le⟩]
      · simp [F, k, show w ∉ A r from fun u => k u.1]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds l] with r hr
      simp [F,A,not_le.mpr hr]
  have l : A (-Real.pi) = ∅ := by
    ext w
    simp [A,not_le.mpr (Complex.neg_pi_lt_arg (w ()))]
  have r : A Real.pi = s := by
    ext w
    simp [A,Complex.arg_le_pi]
  obtain ⟨t, _, et⟩ := intermediate_value_Icc (neg_le_self Real.pi_pos.le) c.continuousOn
    (show a ∈ Set.Icc (∫ w, F (-Real.pi) w ∂directions Unit)
      (∫ w, F Real.pi w ∂directions Unit) by rw [i, i, l, r, measureReal_empty]; exact ⟨p, q⟩)
  exact ⟨A t,m t,g.inter (pieces_cut t),Set.inter_subset_left,(i t).symm.trans et⟩

end CircleRead
#print axioms CircleRead.arc_split
