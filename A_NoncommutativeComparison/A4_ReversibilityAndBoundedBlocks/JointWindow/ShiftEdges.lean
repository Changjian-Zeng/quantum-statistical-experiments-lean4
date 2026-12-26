import Gluing

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Topology Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {R S T : LineData d} {J K L : Set ℝ} {c : ℝ}

set_option maxHeartbeats 600000 in
theorem shift_edges (hj : IsCompact J) (hk : IsCompact K) (hl : IsCompact L)
    (hr : ∀ u ∉ J, R.P u = 1) (hs : ∀ u ∉ K, S.P u = 1) (ht : ∀ u ∉ L, T.P u = 1)
    (ho : ∀ u ∉ J, u ∉ K ∧ u-c ∉ L)
    (hm : ∀ᵐ u : ℝ, R.P u = edgeForward S u * T.P (u-c) * (edgeForward S u)ᴴ) :
    (∀ u ∉ J, openTrace R u =
      openTrace S u * (openTrace T (u-c) * (diskMatrix T.forward (shiftDisk c 0))ᴴ)) ∧
    continued R I =
      continued S I * (continued T I * (diskMatrix T.forward (shiftDisk c 0))ᴴ) := by
  have sub_preserve : MeasurePreserving (fun u : ℝ => u - c) volume volume := by
    simp only [sub_eq_add_neg]
    exact measurePreserving_add_right volume (-c)
  have h₀ := sub_preserve.quasiMeasurePreserving.ae (openTrace_ae hl ht)
  have he : Set.EqOn (openTrace R) (fun u =>
      openTrace S u * (openTrace T (u-c) * (diskMatrix T.forward (shiftDisk c 0))ᴴ)) Jᶜ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hj.isClosed.isOpen_compl
      (openTrace_continuous hj hr) ?_
    · apply (ae_restrict_iff' hj.isClosed.measurableSet.compl).mpr
      filter_upwards [glue_ae R S T c hm,openTrace_ae hj hr,openTrace_ae hk hs,h₀]
        with u hu h₁ h₂ h₃ h
      rw [← h₁ h,hu,h₂ (ho u h).1,h₃ (ho u h).2,Matrix.mul_assoc]
    · intro x hx
      have ha := openTrace_continuousAt hk hs (ho x hx).1
      have hb := openTrace_continuousAt hl ht (ho x hx).2
      have hc : ContinuousAt (fun y => y - c) x := continuousAt_id.sub continuousAt_const
      exact (ha.mul ((hb.comp (f := fun y => y - c) hc).mul continuousAt_const)).continuousWithinAt
  refine ⟨fun _ h => he h,?_⟩
  obtain ⟨b,hb⟩ := hj.bddAbove
  have sub : Tendsto (fun u => u - c) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop (x+c)] with y hy
    exact le_sub_iff_add_le.mpr hy
  have lim := (openTrace_top hk hs).mul (((openTrace_top hl ht).comp sub).mul_const
    (diskMatrix T.forward (shiftDisk c 0))ᴴ)
  apply tendsto_nhds_unique_of_eventuallyEq (openTrace_top hj hr) lim
  filter_upwards [eventually_gt_atTop b] with u hu
  exact he (show u ∉ J from fun hj' => hu.not_ge (hb hj'))

end LieMemory
