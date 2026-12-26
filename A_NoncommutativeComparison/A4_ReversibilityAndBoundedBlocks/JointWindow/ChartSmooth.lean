import PulseData

noncomputable section
namespace LieMemory
open Filter Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator

theorem chart_smooth {d h p : ℕ} {X : Fin h → Space d} {a : Fin h}
    (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ} (D : ∀ i, ContDiffBump (y i))
    (S : ℝ × Coordinates p → LineData d)
    (hs : ∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u))
    (r : Coordinates p → directions X a) {t : ℝ}
    (he : ∀ u ∈ amplitudeBox p t, anchor (X a) + doubledField (lineField S) (1,u) =
      anchor (X a) + (r u).val)
    {z : Coordinates p} (hz : z ∈ amplitudeBox p t) : ContDiffAt ℝ 2 r z := by
  have ha := (exp_line_response (pulseLog X a P.Z j D)
    (pulseLog_measurable X a P.Z j D P.measurable)
    (pulseLog_bounded X a P.Z j D P.bounded.choose_spec) hs).1
  let W := directions X a
  obtain ⟨q,e⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let Q := q.toContinuousLinearMap
  have left (v : W) : Q v.val = v := LinearMap.congr_fun e v
  have hF : ContDiffAt ℝ 2 (doubledField (lineField S)) (1,z) := (ha _).contDiffAt
  have hI : ContDiffAt ℝ 2 (fun u : Coordinates p => ((1:ℝ),u)) z := by fun_prop
  have hQ : ContDiffAt ℝ 2 (fun u => Q (doubledField (lineField S) (1,u))) z :=
    Q.contDiff.contDiffAt.comp z (hF.comp z hI)
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [(amplitude_open t).mem_nhds hz] with u hu
  rw [add_left_cancel (he u hu),left]

end LieMemory
