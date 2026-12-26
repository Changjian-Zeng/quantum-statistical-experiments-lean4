import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {F : Type} [Fintype F] [DecidableEq F]

theorem trace_weight_le {W : Sq F} (hw : IsUnit W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Sq F, T.PosSemidef → T.trace.re ≤ C * (W*T*Wᴴ).trace.re := by
  let R : Sq F := ↑(hw.unit⁻¹)
  have r : R * W = 1 := hw.unit.inv_mul
  have rp : (R * Rᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose R
  refine ⟨(R * Rᴴ).trace.re,(Complex.nonneg_iff.mp rp.trace_nonneg).1,?_⟩
  intro T ht
  have h := psd_le_trace_re_smul_one (ht.mul_mul_conjTranspose_same W)
  have b := (Matrix.le_iff.mp ((loewnerLE_iff_le _ _).mp h)).mul_mul_conjTranspose_same R
  have t := (Complex.nonneg_iff.mp b.trace_nonneg).1
  have e : R * (W * T * Wᴴ) * Rᴴ = T := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.one_mul,Matrix.mul_assoc,
      ← conjTranspose_mul,r,conjTranspose_one,Matrix.mul_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sub_nonneg,mul_comm] at t
  exact t

theorem unit_weight (I : Type) [Fintype I] [DecidableEq I] {W : Sq F} (hw : IsUnit W) :
    IsUnit ((1:Sq I) ⊗ₖ W) := by
  let R : Sq F := ↑(hw.unit⁻¹)
  have l : W * R = 1 := hw.unit.mul_inv
  have r : R * W = 1 := hw.unit.inv_mul
  refine ⟨⟨(1:Sq I) ⊗ₖ W,(1:Sq I) ⊗ₖ R,?_,?_⟩,rfl⟩
  · rw [← mul_kronecker_mul,Matrix.one_mul,l,one_kronecker_one]
  · rw [← mul_kronecker_mul,Matrix.one_mul,r,one_kronecker_one]

end JointLift

#print axioms JointLift.trace_weight_le
#print axioms JointLift.unit_weight
