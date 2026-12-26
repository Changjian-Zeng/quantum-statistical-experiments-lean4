import QuantumCommon.OrbitCap

/-! Orthogonal approximation and a projection estimate for a pair of subspaces. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F]

theorem prefix_move {P : Matrix F F ℂ} (hp : P.IsHermitian) (x y : F → ℂ) :
    star x ⬝ᵥ (P *ᵥ y) = star (P *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← hp.eq, vecMul_conjTranspose, star_star, hp.eq]

theorem prefix_project (W : Submodule ℂ (F → ℂ)) (x : F → ℂ) :
    ∃ c ∈ W, ∀ u ∈ W, star u ⬝ᵥ (x - c) = 0 := by
  classical
  let V : Submodule ℂ (EuclideanSpace ℂ F) :=
    W.comap (WithLp.linearEquiv 2 ℂ (F → ℂ)).toLinearMap
  obtain ⟨P,hP⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have h (v : F → ℂ) : P *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun hP (WithLp.toLp 2 v))
  have hp : P.IsHermitian := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP]
    exact V.starProjection_isSymmetric.adjoint_eq
  refine ⟨P *ᵥ x, ?_, fun u hu => ?_⟩
  · rw [h]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 x)).property
  · have hm : WithLp.toLp 2 u ∈ V := hu
    have he : P *ᵥ u = u := by rw [h, V.starProjection_eq_self_iff.mpr hm]
    rw [dotProduct_sub, prefix_move hp, he, sub_self]

theorem prefix_pyth (x y : F → ℂ) (h : star x ⬝ᵥ y = 0) :
    ∑ t, ‖(x + y) t‖ ^ 2 = (∑ t, ‖x t‖ ^ 2) + ∑ t, ‖y t‖ ^ 2 := by
  have h' : star y ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct, h, star_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← star_dotProduct_self_eq_sum_norm_sq,
    ← star_dotProduct_self_eq_sum_norm_sq, ← star_dotProduct_self_eq_sum_norm_sq,
    star_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h', add_zero, zero_add]

theorem prefix_eval (M : Matrix F F ℂ) (v : F → ℂ) :
    (M * vecProj v).trace = star v ⬝ᵥ (M *ᵥ v) := by
  rw [vecProj, Matrix.mul_vecMulVec]
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, mul_comm]

theorem prefix_cap [DecidableEq F] {Q M : Matrix F F ℂ} (hq : Q.IsHermitian)
    (hi : Q * Q = Q) (hm : M.PosSemidef) (v : F → ℂ) (hv : Q *ᵥ v = v) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ (∑ t, ‖v t‖ ^ 2) * (M * Q).trace.re := by
  have he : Q * vecProj v * Q = vecProj v := by
    have h : star v ᵥ* Q = star v := by rw [← hq.eq, vecMul_conjTranspose, star_star, hv]
    rw [vecProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hv, h]
  have h := orbit_cap hq hi (vecProj_posSemidef v) hm rfl
  rw [he, prefix_eval, vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  exact h

end QuantumCommon
