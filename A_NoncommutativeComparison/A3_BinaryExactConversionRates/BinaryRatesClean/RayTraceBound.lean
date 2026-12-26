import RayBase

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq E]

theorem trace_dominate {H B : Sq E} (hh : H.PosSemidef) (hb : B.PosDef) :
    0 ≤ (B⁻¹ * H).trace.re ∧ H ≤ (B⁻¹ * H).trace.re • B := by
  let R := CFC.sqrt B
  have hs : R * Rᴴ = B := by
    unfold R
    rw [form_root_self,CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
  have ih : (R⁻¹)ᴴ * R⁻¹ = B⁻¹ := by
    rw [← hs,Matrix.mul_inv_rev,Matrix.conjTranspose_nonsing_inv]
  have hi : R * R⁻¹ = 1 := form_root_mul_inv hb
  have hp := hh.mul_mul_conjTranspose_same R⁻¹
  have tr : (R⁻¹ * H * (R⁻¹)ᴴ).trace = (B⁻¹ * H).trace := by
    rw [Matrix.trace_mul_cycle,ih]
  have h : R⁻¹ * H * (R⁻¹)ᴴ ≤ (B⁻¹ * H).trace.re • (1 : Sq E) := by
    simpa only [tr,Complex.coe_smul] using (loewnerLE_iff_le _ _).mp
      (psd_le_trace_re_smul_one hp)
  have e := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hs,
    ← Matrix.mul_assoc R,← Matrix.mul_assoc R,hi,Matrix.one_mul,Matrix.mul_assoc H,
    ← conjTranspose_mul,hi,conjTranspose_one,Matrix.mul_one] at e
  exact ⟨by rw [← tr]; exact (Complex.le_def.mp hp.trace_nonneg).1,Matrix.le_iff.mpr e⟩

theorem trace_bound {A : Sq D} {B : Sq E} (ha : A.PosDef) (hb : B.PosDef)
    (J : Matrix E D ℂ) :
    0 ≤ (B⁻¹ * (J*A*Jᴴ)).trace.re ∧ J*A*Jᴴ ≤ (B⁻¹ * (J*A*Jᴴ)).trace.re • B :=
  trace_dominate (ha.posSemidef.mul_mul_conjTranspose_same J) hb

end RayForms
#print axioms RayForms.trace_dominate
#print axioms RayForms.trace_bound
