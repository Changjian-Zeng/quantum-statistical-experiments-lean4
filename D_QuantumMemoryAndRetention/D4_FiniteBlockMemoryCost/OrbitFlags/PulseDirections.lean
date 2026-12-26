import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped Matrix.Norms.L2Operator ENNReal
variable {d h p : ℕ}

theorem directions_hermitian (X : Fin h → Space d) (a : Fin h) :
    directions X a ≤ hermitianPart d :=
  (stable_subset _ _).trans (generated_hermitian X a)

theorem directions_closed (X : Fin h → Space d) (a : Fin h) :
    ClosedUnderAction (directions X a) :=
  stable_closed _ _

theorem pulseLog_mem (X : Fin h → Space d) (a : Fin h) (D : ℝ → Space d)
    (j : Fin p → Fin h) {y : Fin p → ℝ} (B : ∀ i, ContDiffBump (y i))
    (hd : ∀ u, D u ∈ directions X a) (z : ℝ × Coordinates p) (u : ℝ) :
    pulseLog X a D j B z u ∈ directions X a := by
  rw [pulseLog_apply]
  refine (directions X a).add_mem ((directions X a).smul_mem _ (hd u))
    ((directions X a).sum_mem fun i _ => (directions X a).smul_mem _ ?_)
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  simp only [siteVector, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact stable_turn hh (stable_action _ _) u _ (stable_includes _ _ ⟨j i,rfl⟩)

theorem signedData_mem {D : ℝ → Space d} {V : Submodule ℝ (Space d)}
    (hd : ∀ u, D u ∈ V) (t : BoundaryCircle) : signedData D t ∈ V := by
  unfold signedData
  split
  · exact hd _
  split
  · exact V.neg_mem (hd _)
  · exact V.zero_mem

theorem LineData.forward_memLp (S : LineData d) : MemLp S.forward ∞ circleLaw := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : MemLp (fun t => fun i j => S.forward t i j) ∞ circleLaw := by
    refine memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => ?_
    exact MemLp.of_bound (S.pair.transposed.forward.1 j i).aestronglyMeasurable _
      (S.pair.transposed.bounded j i)
  exact h.continuousLinearMap_comp M

theorem LineData.signed_integrable (S : LineData d) {D : ℝ → Space d} {C : ℝ}
    (hm : Measurable D) (hb : ∀ u, ‖D u‖ ≤ C) :
    Integrable (fun t => (S.forward t)ᴴ * signedData D t * (S.backward t)ᴴ) circleLaw := by
  have h : MemLp (star S.forward * signedData D) ∞ circleLaw :=
    S.forward_memLp.star.mul (signedData_memLp hm hb)
  have k : MemLp (star S.forward * signedData D * star S.backward) ∞ circleLaw :=
    h.mul S.backward_memLp.star
  exact k.integrable le_top

end LieMemory
