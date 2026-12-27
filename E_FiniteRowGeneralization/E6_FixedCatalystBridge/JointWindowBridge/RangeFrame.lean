import CalibratedTest
noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem euclidean_frame (K : Matrix ο ι ℂ) :
    ∃ U : Matrix ο (Fin K.rank) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ * K = K := by
  let W := LinearMap.range (toEuclideanLin K)
  have dim : finrank ℂ W = K.rank :=
    (K.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ο ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis).symm
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr dim)
  let J := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let U := toEuclideanLin.symm J.toLinearMap
  have hU : toEuclideanLin U = J.toLinearMap := toEuclideanLin.apply_symm_apply _
  have hmul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      [DecidableEq β] [DecidableEq γ] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) :
      toEuclideanLin (X*Y) = (toEuclideanLin X).comp (toEuclideanLin Y) :=
    Matrix.toLpLin_mul_same 2 _ _
  have h : Uᴴ * U = 1 := by
    apply toEuclideanLin.injective
    rw [hmul,toEuclideanLin_conjTranspose_eq_adjoint,hU]
    exact J.adjoint_comp_self'.trans (Matrix.toLpLin_one 2).symm
  refine ⟨U,h,?_⟩
  apply toEuclideanLin.injective
  rw [hmul,hmul]
  apply LinearMap.ext
  intro v
  have mem : toEuclideanLin K v ∈ W := LinearMap.mem_range_self _ _
  let w : W := ⟨_,mem⟩
  have eq : toEuclideanLin U (b.repr w) = toEuclideanLin K v := by
    rw [hU]
    change ((b.repr.symm (b.repr w) : W) : EuclideanSpace ℂ ο) = _
    rw [b.repr.symm_apply_apply]
  simp only [LinearMap.comp_apply]
  rw [← eq,← LinearMap.comp_apply (toEuclideanLin Uᴴ) (toEuclideanLin U),
    ← hmul,h]
  exact congrArg (toEuclideanLin U) (LinearMap.congr_fun (Matrix.toLpLin_one 2) _)

def imageFrame (K : Matrix ο ι ℂ) := (euclidean_frame K).choose

theorem imageFrame_iso (K : Matrix ο ι ℂ) : (imageFrame K)ᴴ * imageFrame K = 1 :=
  (euclidean_frame K).choose_spec.1

theorem imageFrame_covers (K : Matrix ο ι ℂ) : imageFrame K * (imageFrame K)ᴴ * K = K :=
  (euclidean_frame K).choose_spec.2

end LieMemory
