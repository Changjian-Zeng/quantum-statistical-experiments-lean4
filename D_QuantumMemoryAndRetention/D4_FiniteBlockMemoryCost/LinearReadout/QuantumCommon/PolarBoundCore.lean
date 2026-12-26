import QuantumCommon.OrbitPhysicalNormalize

namespace QuantumCommon
open Matrix

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- A small invariant space through each coordinate suffices for a common
instrument. The spaces need not be pairwise orthogonal. -/
theorem polar_coordinate_bound (X : σ → Matrix ι ι ℂ) (hx : ∀ i, (X i).IsHermitian)
    (W : ι → Submodule ℂ (ι → ℂ)) (hw : ∀ x, Pi.single x 1 ∈ W x)
    (hi : ∀ x i v, v ∈ W x → X i *ᵥ v ∈ W x)
    (hr : ∀ x, Module.finrank ℂ (W x) ≤ k) : RankExact k X X := by
  have hproj (x : ι) : ∃ F : Matrix ι ι ℂ, Fᴴ = F ∧ F.rank ≤ k ∧
      F *ᵥ Pi.single x 1 = Pi.single x 1 ∧ ∀ i, F * X i = X i * F := by
    let V : Submodule ℂ (EuclideanSpace ℂ ι) :=
      (W x).comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
    obtain ⟨F,hF⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
    have h (v : ι → ℂ) :
        F *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) :=
      congrArg WithLp.ofLp (LinearMap.congr_fun hF (WithLp.toLp 2 v))
    have mem (v : ι → ℂ) : F *ᵥ v ∈ W x := by
      rw [h]
      exact (V.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
    have fix (v : ι → ℂ) (hv : v ∈ W x) : F *ᵥ v = v := by
      have hm : WithLp.toLp 2 v ∈ V := hv
      rw [h, V.starProjection_eq_self_iff.mpr hm]
    have herm : Fᴴ = F := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hF]
      exact V.starProjection_isSymmetric.adjoint_eq
    refine ⟨F, herm, ?_, fix _ (hw x), ?_⟩
    · apply le_trans _ (hr x)
      apply Submodule.finrank_mono (s := LinearMap.range F.mulVecLin)
      rintro _ ⟨v, rfl⟩
      exact mem v
    · intro i
      have stable : F * (X i * F) = X i * F := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec _ (X i)]
        exact fix _ (hi x i _ (mem _))
      have e := congrArg Matrix.conjTranspose stable
      rw [conjTranspose_mul, conjTranspose_mul, herm, (hx i).eq, Matrix.mul_assoc, stable] at e
      exact e.symm
  choose F hherm hle hfix hc using hproj
  refine rankExact_normalize X F ?_ hle hx hc
  intro v hv
  by_contra! hz
  apply hv
  funext x
  have he := congrArg (fun y => star (Pi.single x (1:ℂ)) ⬝ᵥ y) (hz x)
  rw [dotProduct_mulVec, ← hherm x, vecMul_conjTranspose, star_star, hfix x] at he
  simpa using he

end QuantumCommon
