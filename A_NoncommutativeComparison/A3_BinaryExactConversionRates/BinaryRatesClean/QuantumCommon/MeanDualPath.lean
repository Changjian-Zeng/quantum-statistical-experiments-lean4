import QuantumCommon.MeanBasic

/-! Simultaneously transposing the input matrices transposes every
witness of the operator path. The result does not use uniqueness. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mean_dual_unit {V : Sq I} (hv : IsUnit V) : IsUnit (Vᴴ)ᵀ := by
  refine ⟨⟨(Vᴴ)ᵀ,((V⁻¹)ᴴ)ᵀ,?_,?_⟩,rfl⟩
  · rw [← transpose_mul,← conjTranspose_mul,Matrix.mul_nonsing_inv _ (V.isUnit_iff_isUnit_det.mp hv),
      conjTranspose_one,transpose_one]
  · rw [← transpose_mul,← conjTranspose_mul,Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv),
      conjTranspose_one,transpose_one]

theorem mean_dual_field (V : Sq I) (a : I → ℝ) :
    (pairField V a)ᵀ = pairField (Vᴴ)ᵀ a := by
  have h : ((Vᴴ)ᵀ)ᴴ = Vᵀ := by ext i j; simp
  rw [pairField,pairField,transpose_mul,transpose_mul,diagonal_transpose,h,Matrix.mul_assoc]

theorem mean_dual_witness {A B M : Sq I} {s : ℝ}
    (h : HasMean A B s M) : HasMean Aᵀ Bᵀ s Mᵀ := by
  obtain ⟨V,a,b,hv,ha,hb,e,f,g⟩ := h
  refine ⟨(Vᴴ)ᵀ,a,b,mean_dual_unit hv,ha,hb,?_,?_,?_⟩
  · rw [e,mean_dual_field]
  · rw [f,mean_dual_field]
  · rw [g,operatorPath,operatorPath,mean_dual_field]

theorem mean_dual_iff (A B M : Sq I) (s : ℝ) :
    HasMean Aᵀ Bᵀ s Mᵀ ↔ HasMean A B s M := by
  refine ⟨fun h => ?_,mean_dual_witness⟩
  simpa only [transpose_transpose] using mean_dual_witness h

end QuantumCommon
