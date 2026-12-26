import QuantumCommon.ArcSlackHolderSum

/-! Trace power bounds for a positive operator tested against a positive
weight, and for an arbitrary effect. No commutation is required. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 650000

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ} {Q M : Sq I}

private theorem arcSlack_diag (Q U : Sq I) (d : I → ℝ) :
    (Q * (U * realDiag d * Uᴴ)).trace.re =
      ∑ i, ((Uᴴ * Q * U) i i).re * d i := by
  rw [← Matrix.mul_assoc Q,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.trace,diag,realDiag,mul_diagonal,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem arcSlack_weight (Q : Sq I) (U : unitary (Sq I)) :
    Q.trace.re = ∑ i, (((U : Sq I)ᴴ * Q * (U : Sq I)) i i).re := by
  have he : ((U : Sq I)ᴴ * Q * (U : Sq I)).trace = Q.trace := by
    rw [trace_mul_cycle,show (U : Sq I) * (U : Sq I)ᴴ = 1 from Unitary.coe_mul_star_self U,Matrix.one_mul]
  rw [← he]
  simp only [Matrix.trace,diag,Complex.re_sum]

theorem arcSlackHolder_weighted (hp : 1 ≤ p) (hm : M.PosSemidef) (hq : Q.PosSemidef) :
    (Q*M).trace.re ≤ Q.trace.re^(1-1/p) * (Q * mpow M p).trace.re^(1/p) := by
  let U := hm.1.eigenvectorUnitary
  let d := hm.1.eigenvalues
  let w i := (((U : Sq I)ᴴ * Q * (U : Sq I)) i i).re
  have hw (i : I) : 0 ≤ w i :=
    (Complex.nonneg_iff.mp ((hq.conjTranspose_mul_mul_same (U : Sq I)).diag_nonneg (i := i))).1
  have he : (Q*M).trace.re = ∑ i, w i * d i :=
    (congrArg (fun Z => (Q * Z).trace.re) (spec_eq hm.1)).trans (arcSlack_diag _ _ _)
  rw [he,arcSlack_weight Q U,mpow_eq hm.1,arcSlack_diag]
  exact arcSlackHolder_sum hp hw hm.eigenvalues_nonneg

theorem arcSlackHolder_matrix (hp : 1 ≤ p) (hm : M.PosSemidef) (hq : Q.PosSemidef)
    (hu : (1-Q).PosSemidef) :
    (Q*M).trace.re ≤ Q.trace.re^(1-1/p) * (mpow M p).trace.re^(1/p) := by
  let U := hm.1.eigenvectorUnitary
  let d := hm.1.eigenvalues
  let w i := (((U : Sq I)ᴴ * Q * (U : Sq I)) i i).re
  have hw (i : I) : 0 ≤ w i :=
    (Complex.nonneg_iff.mp ((hq.conjTranspose_mul_mul_same (U : Sq I)).diag_nonneg (i := i))).1
  have hg : (U : Sq I)ᴴ * (U : Sq I) = 1 := Unitary.coe_star_mul_self U
  have hv : ((1 : Sq I) - (U : Sq I)ᴴ * Q * (U : Sq I)).PosSemidef := by
    have h := hu.conjTranspose_mul_mul_same (U : Sq I)
    rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hg] at h
  have hf (i : I) : w i ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hv.diag_nonneg (i := i))).1
    rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at h
    exact sub_nonneg.mp h
  have he : (Q*M).trace.re = ∑ i, w i * d i :=
    (congrArg (fun Z => (Q * Z).trace.re) (spec_eq hm.1)).trans (arcSlack_diag _ _ _)
  have ht : (mpow M p).trace.re = ∑ i, d i ^ p := by
    rw [mpow_eq hm.1,trace_mul_cycle,hg,Matrix.one_mul,
      realDiag,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]
  rw [he,arcSlack_weight Q U,ht]
  exact arcSlackHolder_sum_le hp hw hf hm.eigenvalues_nonneg

end QuantumCommon
