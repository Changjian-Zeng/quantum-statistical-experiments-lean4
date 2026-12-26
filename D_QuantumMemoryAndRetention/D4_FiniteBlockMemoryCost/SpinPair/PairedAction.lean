import Tables
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace PairedTransfer
open InnerProductSpace Module ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000

variable {I J D H E : Type} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ H] in
def mixture (u : I → H) (w : I → ℝ) : H →L[ℂ] H :=
  ∑ i, (w i : ℂ) • rankOne ℂ (u i) (u i)

def send (K : D → H →L[ℂ] E) : (H →L[ℂ] H) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun S := ∑ d, ((K d).comp S).comp (adjoint (K d))
  map_add' S T := by
    simp only [comp_add, add_comp, Finset.sum_add_distrib]
  map_smul' c S := by
    simp only [comp_smul, smul_comp, RingHom.id_apply, Finset.smul_sum]

theorem send_rank (K : D → H →L[ℂ] E) (x : H) :
    send K (rankOne ℂ x x) = ∑ d, rankOne ℂ (K d x) (K d x) := by
  change ∑ d, ((K d).comp (rankOne ℂ x x)).comp (adjoint (K d)) = _
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ext y
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, adjoint_inner_right, map_smul]

theorem send_mixture (K : D → H →L[ℂ] E) (u : I → H) (w : I → ℝ) :
    send K (mixture u w) = ∑ i, (w i : ℂ) • ∑ d, rankOne ℂ (K d (u i)) (K d (u i)) := by
  simp only [mixture, map_sum, map_smul, send_rank]

theorem send_trace (K : D → H →L[ℂ] E) (h : ∑ d, (adjoint (K d)).comp (K d) = 1)
    (S : H →L[ℂ] H) :
    LinearMap.trace ℂ E (send K S).toLinearMap = LinearMap.trace ℂ H S.toLinearMap := by
  have c : ∑ d, ((adjoint (K d)).comp (K d)).comp S = S := by
    ext x
    simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.one_apply_eq_self] using DFunLike.congr_fun h (S x)
  change LinearMap.trace ℂ E (∑ d, ((K d).comp S).comp (adjoint (K d))).toLinearMap = _
  conv_rhs => rw [← c]
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact LinearMap.trace_comp_cycle' S.toLinearMap (K d).toLinearMap (adjoint (K d)).toLinearMap

theorem send_positive (K : D → H →L[ℂ] E) {S : H →L[ℂ] H} (hs : 0 ≤ S) :
    0 ≤ send K S := by
  change 0 ≤ ∑ d, ((K d).comp S).comp (adjoint (K d))
  refine Finset.sum_nonneg fun d _ => ?_
  exact nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hs).conj_adjoint (K d))

end PairedTransfer
