import QuantumCommon.JdGramNorm
import QuantumCommon.AtAngleOrder

/-! Overlaps of partial isometries measured with their actual multiplicities. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000
variable {I : Type} [Fintype I] {U V : Sq I}

theorem atForward_dot (A B : Sq I) :
    (Aᴴ*B).trace = star (fun x : I × I => A x.2 x.1) ⬝ᵥ
      (fun x : I × I => B x.2 x.1) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply]

theorem atForward_cauchy (A B : Sq I) :
    ‖(Aᴴ*B).trace‖^2 ≤ (Aᴴ*A).trace.re * (Bᴴ*B).trace.re := by
  rw [atForward_dot, atForward_dot A A, atForward_dot B B, jdGram_size_sq,
    jdGram_size_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (jdGram_cauchy _ _) _

theorem atForward_partial_power (hu : U*Uᴴ*U = U) (n : ℕ) :
    tensorPowerMat U n * (tensorPowerMat U n)ᴴ * tensorPowerMat U n = tensorPowerMat U n := by
  rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, tensorPowerMat_mul,hu]

theorem atForward_initial (hu : U*Uᴴ*U = U) :
    (Uᴴ*U)*(Uᴴ*U) = Uᴴ*U := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U,hu]

theorem atForward_partial_compress (hu : U*Uᴴ*U = U) (V : Sq I) :
    (Uᴴ*(V*(Uᴴ*U))).trace = (Uᴴ*V).trace := by
  have hh := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc] at hh
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hh]

variable [DecidableEq I]

theorem atForward_partial_le (hu : U*Uᴴ*U = U) (hv : V*Vᴴ*V = V) :
    ‖(Uᴴ*V).trace‖ ≤ (Uᴴ*U).trace.re := by
  let P := Uᴴ * U
  have he : P*P = P := atForward_initial hu
  have hh : Pᴴ = P := (posSemidef_conjTranspose_mul_self U).isHermitian.eq
  have hq : (1 - Vᴴ*V).PosSemidef := by
    apply Matrix.le_iff.mp
    exact atAngle_proj_le isHermitian_one (Matrix.one_mul _)
      (posSemidef_conjTranspose_mul_self V).isHermitian (atForward_initial hv) (Matrix.one_mul _)
  have ht : ((V*P)ᴴ*(V*P)).trace.re ≤ P.trace.re := by
    have h := (Complex.nonneg_iff.mp
      (hq.conjTranspose_mul_mul_same P).trace_nonneg).1
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hh,he,trace_sub,Complex.sub_re,
      Matrix.mul_assoc, Matrix.mul_assoc Vᴴ V] at h
    rw [conjTranspose_mul,hh,Matrix.mul_assoc]
    exact sub_nonneg.mp h
  have hp : 0 ≤ P.trace.re := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self U).trace_nonneg).1
  have h := atForward_cauchy U (V*P)
  rw [atForward_partial_compress hu] at h
  apply le_of_sq_le_sq _ hp
  rw [sq P.trace.re]
  exact h.trans (mul_le_mul_of_nonneg_left ht hp)

theorem atForward_partial (hu : U*Uᴴ*U = U) (hv : V*Vᴴ*V = V) :
    ‖(Uᴴ*V).trace‖ ≤ min (Uᴴ*U).trace.re (Vᴴ*V).trace.re := by
  refine le_min (atForward_partial_le hu hv) ?_
  have he := atForward_partial_le hv hu
  have hh : star (Uᴴ*V).trace = (Vᴴ*U).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rwa [← hh, norm_star] at he

end QuantumCommon
