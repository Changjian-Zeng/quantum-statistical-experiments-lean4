import QuantumCommon.MeanAccuracy
import Small

/-! Optimal binary tests for a Hermitian difference of trace zero.
The norm convention is half the sum of absolute eigenvalues, exactly
as in the finite-error conversion statements. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {A B X E : Sq I}

theorem frame_trace_test (hx : X.PosSemidef) (he : BinaryEffect E) :
    0 ≤ (X*E).trace.re ∧ (X*E).trace.re ≤ X.trace.re := by
  have h := (Complex.nonneg_iff.mp (positive_trace_product hx he.2).1).1
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at h
  exact ⟨(Complex.nonneg_iff.mp (positive_trace_product hx he.1).1).1,sub_nonneg.mp h⟩

theorem frame_trace_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : A.trace = B.trace) (he : BinaryEffect E) :
    |((A-B)*E).trace.re| ≤ traceDist A B ha hb := by
  obtain ⟨P,N,hp,hn,hd,ep,en⟩ := dist_exact ha hb ht
  have hP := frame_trace_test hp he
  have hN := frame_trace_test hn he
  rw [hd,Matrix.sub_mul,trace_sub,Complex.sub_re,abs_le]
  constructor <;> linarith

theorem frame_trace_optimum (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : A.trace = B.trace) :
    ∃ E : Sq I, BinaryEffect E ∧ E*E = E ∧
      ((A-B)*E).trace.re = traceDist A B ha hb := by
  let H := ha.sub hb
  let U : Sq I := H.eigenvectorUnitary
  let d := H.eigenvalues
  let f (i : I) : ℝ := if 0 ≤ d i then 1 else 0
  let P := realDiag f
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hx : A-B = U * realDiag d * Uᴴ := spec_eq H
  have hsum : ∑ i, d i = 0 := by
    rw [← small_re_trace hu d,← hx,trace_sub,ht,sub_self,Complex.zero_re]
  have hp : P.PosSemidef := by
    exact PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨by
      change 0 ≤ f i
      simp only [f]
      split <;> norm_num,rfl⟩)
  have hf : (1-P).PosSemidef := by
    have e : 1-P = realDiag (fun i => 1 - f i) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [P,realDiag]
      · simp [P,realDiag,h]
    rw [e]
    exact PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨by
      change 0 ≤ 1-f i
      simp only [f]
      split <;> norm_num,rfl⟩)
  have hid : P*P=P := by
    unfold P
    rw [realDiag_mul]
    apply congrArg realDiag
    funext i
    simp only [f]
    split <;> norm_num
  refine ⟨U * P * Uᴴ,⟨hp.mul_mul_conjTranspose_same U,?_⟩,?_,?_⟩
  · have h := hf.mul_mul_conjTranspose_same U
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu'] at h
  · simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one,
      Matrix.mul_assoc U P P,hid]
  · have he : (A-B)*(U*P*Uᴴ) = U*(realDiag d * P)*Uᴴ := by
      rw [hx]
      simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
    have g (i : I) : d i * f i = (|d i| + d i)/2 := by
      by_cases h : 0 ≤ d i
      · rw [show f i = 1 from ite_eq_left h,abs_of_nonneg h]
        ring
      · rw [show f i = 0 from ite_eq_right h,abs_of_neg (lt_of_not_ge h)]
        ring
    rw [he,show P = realDiag f from rfl,realDiag_mul,small_re_trace hu]
    simp only [g,← Finset.sum_div,Finset.sum_add_distrib,hsum,add_zero]
    rfl

end QuantumCommon
