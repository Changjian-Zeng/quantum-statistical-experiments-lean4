import QuantumCommon.ArcTaylorOrbitLayer
import Mathlib.LinearAlgebra.Trace

/-! Orthogonal projections in ordinary coordinates and their commutants. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module WithLp
open scoped ComplexOrder InnerProductSpace
set_option maxHeartbeats 900000
variable {I : Type} [Fintype I] [DecidableEq I]
  {S : StarSubalgebra ℂ (Sq I)} {W : Submodule ℂ (I → ℂ)}

private def arcOrbitEuclidean (W : Submodule ℂ (I → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ I) :=
  W.comap (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap

def arcOrbitProj (W : Submodule ℂ (I → ℂ)) : Sq I :=
  Matrix.toEuclideanLin.symm (arcOrbitEuclidean W).starProjection.toLinearMap

private theorem arcOrbitProj_eval (W : Submodule ℂ (I → ℂ)) (v : I → ℂ) :
    arcOrbitProj W *ᵥ v = ofLp ((arcOrbitEuclidean W).starProjection (toLp 2 v)) := by
  have h : Matrix.toEuclideanLin (arcOrbitProj W) =
      (arcOrbitEuclidean W).starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  exact congrArg (fun L : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I =>
    ofLp (L (toLp 2 v))) h

theorem arcOrbitProj_hermitian (W : Submodule ℂ (I → ℂ)) : (arcOrbitProj W).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,arcOrbitProj,LinearEquiv.apply_symm_apply]
  exact (arcOrbitEuclidean W).starProjection_isSymmetric

theorem arcOrbitProj_mem (W : Submodule ℂ (I → ℂ)) (v : I → ℂ) :
    arcOrbitProj W *ᵥ v ∈ W := by
  rw [arcOrbitProj_eval]
  exact (arcOrbitEuclidean W).starProjection_apply_mem (toLp 2 v)

theorem arcOrbitProj_fix {v : I → ℂ} (hv : v ∈ W) : arcOrbitProj W *ᵥ v = v := by
  rw [arcOrbitProj_eval]
  have h : toLp 2 v ∈ arcOrbitEuclidean W := hv
  rw [Submodule.starProjection_eq_self_iff.mpr h]

theorem arcOrbitProj_idem (W : Submodule ℂ (I → ℂ)) :
    arcOrbitProj W * arcOrbitProj W = arcOrbitProj W := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,arcOrbitProj_fix (arcOrbitProj_mem W _)]

theorem arcOrbitProj_pos (W : Submodule ℂ (I → ℂ)) : (arcOrbitProj W).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (arcOrbitProj W)
  rwa [(arcOrbitProj_hermitian W).eq,arcOrbitProj_idem] at h

theorem arcOrbitProj_range (W : Submodule ℂ (I → ℂ)) :
    LinearMap.range (arcOrbitProj W).mulVecLin = W := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact arcOrbitProj_mem W x
  · exact fun v hv => ⟨v,arcOrbitProj_fix hv⟩

theorem arcOrbitProj_trace (W : Submodule ℂ (I → ℂ)) :
    (arcOrbitProj W).trace = (finrank ℂ W : ℂ) := by
  have h : LinearMap.IsProj W (arcOrbitProj W).toLin' :=
    ⟨arcOrbitProj_mem W,fun _ => arcOrbitProj_fix⟩
  rw [← Matrix.trace_toLin'_eq]
  exact h.trace

theorem arcOrbitProj_sub (W : Submodule ℂ (I → ℂ)) (v : I → ℂ) :
    v - arcOrbitProj W *ᵥ v ∈ arcOrbitPerp W := by
  intro u hu
  rw [arcOrbitProj_eval,dotProduct_comm]
  exact (arcOrbitEuclidean W).sub_starProjection_mem_orthogonal (toLp 2 v) (toLp 2 u) hu

theorem arcOrbitProj_zero {v : I → ℂ} (hv : v ∈ arcOrbitPerp W) :
    arcOrbitProj W *ᵥ v = 0 := by
  have h : toLp 2 v ∈ (arcOrbitEuclidean W)ᗮ := by
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact hv (ofLp u) hu
  rw [arcOrbitProj_eval,(arcOrbitEuclidean W).starProjection_apply_eq_zero_iff.mpr h]
  rfl

theorem arcOrbitProj_commute (hw : ∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W)
    {M : Sq I} (hm : M ∈ S) : Commute (arcOrbitProj W) M := by
  let P := arcOrbitProj W
  have h (A : Sq I) (ha : A ∈ S) : P * (A * P) = A * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (hw _ ha _ (arcOrbitProj_mem W _))
  have he := congrArg Matrix.conjTranspose (h Mᴴ (S.star_mem' hm))
  have hp : Pᴴ = P := (arcOrbitProj_hermitian W).eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp,Matrix.mul_assoc] at he
  exact he.symm.trans (h M hm)

end QuantumCommon
