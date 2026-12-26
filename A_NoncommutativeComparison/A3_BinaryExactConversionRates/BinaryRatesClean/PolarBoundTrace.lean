import PolarBound
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
namespace TargetForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem trace_rank {A : Sq D} (ha : A.IsHermitian)
    (hl : ∀ x : D → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ 4 * (star x ⬝ᵥ x).re) :
    A.trace.re ≤ 4 * (A.rank : ℝ) := by
  classical
  have bound (i : D) : ha.eigenvalues i ≤ 4 := by
    have unit : (star ⇑(ha.eigenvectorBasis i) ⬝ᵥ ⇑(ha.eigenvectorBasis i)).re = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        ha.eigenvectorBasis.orthonormal.1 i]
      simp
    have t := hl ⇑(ha.eigenvectorBasis i)
    rw [unit, mul_one] at t
    rw [ha.eigenvalues_eq]
    exact t
  rw [ha.trace_eq_sum_eigenvalues, Complex.re_sum, ha.rank_eq_card_non_zero_eigs]
  change (∑ i, ha.eigenvalues i) ≤ 4 * (Fintype.card {i // ha.eigenvalues i ≠ 0} : ℝ)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => ha.eigenvalues i ≠ 0)]
  have z : (∑ i : {j // ¬ ha.eigenvalues j ≠ 0}, ha.eigenvalues i) = 0 :=
    Finset.sum_eq_zero fun i _ => not_not.mp i.property
  rw [z, add_zero]
  calc
    _ ≤ ∑ _i : {j // ha.eigenvalues j ≠ 0}, (4 : ℝ) :=
      Finset.sum_le_sum fun i _ => bound i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem polar_trace {T : Sq D}
    (h : ∀ x : D → ℂ, ‖star x ⬝ᵥ (T *ᵥ x)‖ ≤ (star x ⬝ᵥ x).re) :
    (Tᴴ * T).trace.re ≤ 4 * (T.rank : ℝ) := by
  rw [← Matrix.rank_conjTranspose_mul_self T]
  refine trace_rank (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian fun x => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  exact polar_norm h x

end TargetForms
#print axioms TargetForms.trace_rank
#print axioms TargetForms.polar_trace
