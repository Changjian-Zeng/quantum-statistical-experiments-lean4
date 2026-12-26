import LieMemoryCancellation
import CoupledPaths

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem affine_mean {d p : ℕ} [NeZero d] {δ : ℝ} {μ : Measure (Coordinates p)}
    [IsProbabilityMeasure μ] (hb : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 δ)
    (hs : MeasurePreserving (fun x => -x) μ μ)
    {L : Space d} (hl : L.IsHermitian) (V : Coordinates p →L[ℝ] Space d)
    (S : Coordinates p → ℂ → Space d)
    (he : ∀ᵐ x ∂μ, doubledField S x = L + V x) :
    Integrable (doubledField S) μ ∧
      cfc Real.log (gibbs L) = (∫ x, doubledField S x ∂μ) + logOffset L • (1 : Space d) := by
  have hi : Integrable V μ := by
    apply Integrable.of_bound V.continuous.aestronglyMeasurable (‖V‖ * δ)
    filter_upwards [hb] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (V.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hz : (∫ x, V x ∂μ) = 0 := by
    have e := hs.integral_comp measurableEmbedding_neg V
    simp only [map_neg, integral_neg] at e
    apply Matrix.ext
    intro i j
    exact CharZero.neg_eq_self_iff.mp (congrArg (fun A : Space d => A i j) e)
  have ha : doubledField S =ᵐ[μ] fun x => L + V x := he
  refine ⟨((integrable_const L).add hi).congr ha.symm, ?_⟩
  rw [gibbs_log hl, integral_congr_ae ha, integral_add (integrable_const L) hi, hz, add_zero,
    integral_const, probReal_univ, one_smul]

end LieMemory
