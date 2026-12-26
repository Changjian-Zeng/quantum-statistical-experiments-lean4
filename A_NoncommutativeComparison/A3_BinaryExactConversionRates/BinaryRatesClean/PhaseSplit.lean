import ReadMatrix

noncomputable section
namespace CircleRead
open MeasureTheory SphereCalculus SphereMoments Filter Topology
open scoped Function ENNReal

theorem phase_singleton (x : Unit → ℂ) (p : x () ≠ 0) :
    directions Unit {x} = 0 := by
  let _ := directions_prob Unit
  let _ : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    Set.Ioc.infinite (neg_lt_self Real.pi_pos)
  let u := (Infinite.natEmbedding (Set.Ioc (-Real.pi) Real.pi)).trans
    Circle.argEquiv.symm.toEmbedding
  let R := fun (n : ℕ) (w : Unit → ℂ) => (u n : ℂ) • w
  have c (n) : Continuous (R n) := by unfold R; fun_prop
  have m (n) : (directions Unit).map (R n) = directions Unit := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (c n).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact phase_real (u n).norm_coe f.continuous
  let s := fun n => R n ⁻¹' {x}
  have q (n) : directions Unit (s n) = directions Unit {x} := by
    unfold s
    rw [← Measure.map_apply (c n).measurable (measurableSet_singleton x), m n]
  have d : Pairwise (Disjoint on s) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro w a b
    change R i w = x at a
    change R j w = x at b
    have ne : w () ≠ 0 := by
      intro e
      apply p
      rw [← a]
      simp [R,e]
    apply h
    exact u.injective (Subtype.ext (mul_right_cancel₀ ne (congrFun (a.trans b.symm) ())))
  by_contra e
  have l := measure_iUnion (μ := directions Unit) d fun n =>
    (c n).measurable (measurableSet_singleton x)
  simp_rw [q] at l
  rw [ENNReal.tsum_const_eq_top_of_ne_zero e] at l
  exact measure_ne_top _ _ l

theorem phase_ae (t : ℝ) :
    ∀ᵐ w ∂directions Unit, Complex.arg (w ()) ≠ t := by
  let x : Unit → ℂ := fun _ => Complex.exp ((t : ℂ) * Complex.I)
  have e : ∀ᵐ w ∂directions Unit, w ≠ x :=
    ae_iff.mpr (by simpa using phase_singleton x (Complex.exp_ne_zero _))
  filter_upwards [e, directions_unit Unit] with w n u
  intro h
  apply n
  funext i
  cases i
  have v := Complex.norm_mul_exp_arg_mul_I (w ())
  rw [shift_unit_norm u, Complex.ofReal_one, one_mul, h] at v
  exact v.symm

theorem phase_split {s : Set (Unit → ℂ)} (h : MeasurableSet s) {a : ℝ}
    (p : 0 ≤ a) (q : a ≤ (directions Unit).real s) :
    ∃ t : Set (Unit → ℂ), MeasurableSet t ∧ t ⊆ s ∧ (directions Unit).real t = a := by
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
  exact ⟨A t,m t,Set.inter_subset_left,(i t).symm.trans et⟩

end CircleRead
#print axioms CircleRead.phase_singleton
#print axioms CircleRead.phase_ae
#print axioms CircleRead.phase_split
