import QuantumCommon.SignedTest
import QuantumCommon.ScaleBlock

/-! An upper bound for the compressed trace, including the operator
consequence of equality. No commutative hypothesis is imposed. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E F : Sq J} {Z : Sq (I × J)} {c : ℝ}

theorem face_trace (he : E*E = E) (hf : F.IsHermitian)
    (hd : ((c:ℂ) • F - F*E*F).PosSemidef)
    (hz : Z.PosSemidef) (hF : ((1:Sq I) ⊗ₖ F)*Z = Z) :
    (((1:Sq I) ⊗ₖ E)*Z*((1:Sq I) ⊗ₖ E)).trace.re ≤ c*Z.trace.re ∧
    (c*Z.trace.re ≤ (((1:Sq I) ⊗ₖ E)*Z*((1:Sq I) ⊗ₖ E)).trace.re →
      ((1:Sq I) ⊗ₖ ((c:ℂ) • F - F*E*F))*Z = 0) := by
  let P := (1:Sq I) ⊗ₖ E
  let Q := (1:Sq I) ⊗ₖ F
  let D := (1:Sq I) ⊗ₖ ((c:ℂ) • F - F*E*F)
  have hp : P*P = P := by
    unfold P
    rw [← mul_kronecker_mul,he,Matrix.one_mul]
  have hq : Qᴴ = Q := by
    unfold Q
    rw [conjTranspose_kronecker,conjTranspose_one,hf.eq]
  change Q*Z = Z at hF
  have hqz : Z*Q = Z := by
    simpa only [conjTranspose_mul,hq,hz.1.eq] using congrArg Matrix.conjTranspose hF
  have hD : D = (c:ℂ) • Q - Q*P*Q := by
    unfold D P Q
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
    ext ⟨i,j⟩ ⟨u,v⟩
    simp only [kroneckerMap_apply, Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have ee : (Q*P*Q*Z).trace = (P*Z*P).trace := by
    rw [Matrix.mul_assoc (Q*P),hF,Matrix.mul_assoc,trace_mul_comm Q,Matrix.mul_assoc,hqz,
      trace_mul_comm (P*Z) P,← Matrix.mul_assoc,hp]
  have e : (D*Z).trace.re = c*Z.trace.re - (P*Z*P).trace.re := by
    rw [hD,Matrix.sub_mul,Matrix.smul_mul,hF,trace_sub,ee,trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul]
  have h := positive_trace_product ((Matrix.PosSemidef.one : (1:Sq I).PosSemidef).kronecker hd) hz
  have h₀ : (0:ℂ) ≤ (D*Z).trace := h.1
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h₀
  rw [e,sub_nonneg] at hr
  refine ⟨hr,fun hu => h.2.mp ?_⟩
  exact Complex.ext (e.trans (sub_eq_zero.mpr (le_antisymm hu hr))) hi.symm

end QuantumCommon
