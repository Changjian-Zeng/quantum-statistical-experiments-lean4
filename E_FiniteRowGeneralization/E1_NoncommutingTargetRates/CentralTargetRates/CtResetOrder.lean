import DirectionalCalibration
import SymmetricCondition

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

variable {E A : Sq J}

theorem supported_upper (hs : Eᴴ = E) (he : E * E = E)
    (ha : A.IsHermitian) (h : E * A = A) : A ≤ ‖A‖ • E := by
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,ha.eq,hs] at h'
  have hz := IsSelfAdjoint.le_algebraMap_norm_self A ha.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff] at hz
  have hk := hz.mul_mul_conjTranspose_same E
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,hs,h,Matrix.sub_mul,Matrix.smul_mul,he,h'] at hk
  exact Matrix.le_iff.mpr hk

theorem relative_positive (hs : Eᴴ = E) (he : E * E = E)
    (ha : A.IsHermitian) (h : E * A = A) {t : ℝ} (ht : ‖A‖ ≤ t) :
    (t • E + A).PosSemidef := by
  have hp : 0 ≤ E := by
    have hh := posSemidef_conjTranspose_mul_self E
    rwa [hs,he,← Matrix.nonneg_iff_posSemidef] at hh
  have hh := supported_upper hs he ha.neg (by rw [Matrix.mul_neg,h])
  rw [norm_neg] at hh
  simpa only [sub_neg_eq_add] using Matrix.le_iff.mp
    (hh.trans (smul_le_smul_of_nonneg_right ht hp))

theorem channel_supported_upper (D : CPTPMap J J) (hs : Eᴴ = E) (he : E * E = E)
    (hD : D.apply E = E) (ha : A.IsHermitian) (h : E * A = A) :
    D.apply A ≤ ‖A‖ • E := by
  have hh := D.apply_loewnerLE (Matrix.le_iff.mp (supported_upper hs he ha h))
  change D.apply A ≤ D.apply (‖A‖ • E) at hh
  rwa [← Complex.coe_smul,D.apply_smul,hD,Complex.coe_smul] at hh

theorem channel_supported_norm (D : CPTPMap J J) (hs : Eᴴ = E) (he : E * E = E)
    (hD : D.apply E = E) (ha : A.IsHermitian) (h : E * A = A) :
    ‖D.apply A‖ ≤ ‖A‖ := by
  have hu := channel_supported_upper D hs he hD ha h
  have hl := channel_supported_upper D hs he hD ha.neg (by rw [Matrix.mul_neg,h])
  rw [norm_neg,← zero_sub,D.apply_sub,D.apply_zero,zero_sub,neg_le] at hl
  have hE : ‖E‖ ≤ 1 := by
    have hh := E.l2_opNorm_conjTranspose_mul_self
    rw [hs,he] at hh
    nlinarith
  have hb := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu (D.apply_isHermitian ha).isSelfAdjoint
  rw [norm_neg,max_self,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (mul_le_of_le_one_right (norm_nonneg _) hE)

theorem channel_supported (D : CPTPMap J J) (hs : Eᴴ = E) (he : E * E = E)
    (hD : D.apply E = E) (ha : A.PosSemidef) (h : E * A = A) :
    E * D.apply A = D.apply A := by
  have hp : E.PosSemidef := by
    simpa [hs,he] using posSemidef_conjTranspose_mul_self E
  have hu := channel_supported_upper D hs he hD ha.isHermitian h
  have hr := domain_range (D.apply_posSemidef ha) (hp.smul (norm_nonneg A))
    (domain_of_le (Matrix.le_iff.mp hu))
  apply SymmetricCondition.projection_mul_of_le he
  refine hr.trans ?_
  rintro _ ⟨v,rfl⟩
  exact ⟨‖A‖ • v, by rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,mulVec_smul]⟩

end CentralTargetRates
