import QuantumCommon.OrbitPhysicalNormalize
import QuantumCommon.TensorRange

/-! A finite list of pure rows can use the span of the vectors at every
tensor length. Compressed coordinate projectors handle its complement. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem pure_projection (W : Submodule ℂ (ι → ℂ)) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P.rank ≤ Module.finrank ℂ W ∧
      (∀ v ∈ W, P *ᵥ v = v) ∧ P * P = P := by
  let V : Submodule ℂ (EuclideanSpace ℂ ι) :=
    W.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  obtain ⟨P,hP⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have h (v : ι → ℂ) :
      P *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun hP (WithLp.toLp 2 v))
  have mem (v : ι → ℂ) : P *ᵥ v ∈ W := by
    rw [h]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
  have fix (v : ι → ℂ) (hv : v ∈ W) : P *ᵥ v = v := by
    have hm : WithLp.toLp 2 v ∈ V := hv
    rw [h,V.starProjection_eq_self_iff.mpr hm]
  refine ⟨P,?_,?_,fix,?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hP]
    exact V.starProjection_isSymmetric.adjoint_eq
  · apply Submodule.finrank_mono (s := LinearMap.range P.mulVecLin)
    rintro _ ⟨v,rfl⟩
    exact mem v
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact fix _ (mem _)

private theorem pure_single_rank (i : ι) : (Matrix.single i i (1 : ℂ)).rank ≤ 1 := by
  have h : Matrix.single i i (1 : ℂ) =
      vecMulVec (Pi.single i 1) (Pi.single i 1) := by
    ext a b
    rw [Matrix.single_apply,Matrix.vecMulVec_apply,Pi.single_apply,Pi.single_apply]
    by_cases ha : i = a
    · subst a
      by_cases hb : i = b
      · subst b
        simp
      · simp [hb,Ne.symm hb]
    · simp [ha,Ne.symm ha]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- A single instrument serves every vector on the list. -/
theorem pure_family_rank {σ : Type} [Fintype σ] [Nonempty σ] (x : σ → ι → ℂ) :
    RankExact (Fintype.card σ) (fun i => vecProj (x i)) (fun i => vecProj (x i)) := by
  let W := Submodule.span ℂ (Set.range x)
  obtain ⟨P,hP,hr,hx,hPP⟩ := pure_projection W
  let C := 1 - P
  let K : Option ι → Matrix ι ι ℂ
    | none => P
    | some i => C * Matrix.single i i 1 * C
  have hc : C * C = C := by
    simp only [C,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPP,
      sub_self,sub_zero]
  have hsum : ∑ i : ι, K (some i) = C := by
    change (∑ i : ι, C * Matrix.single i i 1 * C) = C
    rw [← Matrix.sum_mul,← Matrix.mul_sum,Matrix.sum_single_one,Matrix.mul_one,hc]
  apply rankExact_normalize _ K _ _ (fun i => (vecProj_posSemidef _).isHermitian)
  · rintro (_|i) j
    · change P * vecProj (x j) = vecProj (x j) * P
      have hj : P * vecProj (x j) = vecProj (x j) := by
        rw [vecProj,Matrix.mul_vecMulVec,hx _ (Submodule.subset_span (Set.mem_range_self j))]
      have he := congrArg Matrix.conjTranspose hj
      rw [conjTranspose_mul,hP,(vecProj_posSemidef _).isHermitian.eq] at he
      exact hj.trans he.symm
    · have hj : C * vecProj (x j) = 0 := by
        rw [show C = 1 - P from rfl, Matrix.sub_mul,Matrix.one_mul,vecProj,
          Matrix.mul_vecMulVec,hx _ (Submodule.subset_span (Set.mem_range_self j)),sub_self]
      have he := congrArg Matrix.conjTranspose hj
      have hC : Cᴴ = C := by simp [C,hP]
      rw [conjTranspose_mul,hC,(vecProj_posSemidef _).isHermitian.eq,conjTranspose_zero] at he
      simp only [K,Matrix.mul_assoc,hj,Matrix.mul_zero,← Matrix.mul_assoc (vecProj (x j)),
        he,Matrix.zero_mul]
  · intro v hv
    by_contra! hz
    have h1 : P *ᵥ v = 0 := hz none
    have h2 : C *ᵥ v = 0 := by
      rw [← hsum, Matrix.sum_mulVec]
      exact Finset.sum_eq_zero (fun i _ => hz (some i))
    simp only [C,Matrix.sub_mulVec,Matrix.one_mulVec,h1,sub_zero] at h2
    exact hv h2
  · rintro (_|i)
    · exact hr.trans (finrank_range_le_card x)
    · exact (memory_factor_rank C _ C).trans
        ((pure_single_rank i).trans (Fintype.card_pos (α := σ)))

omit [Fintype ι] [DecidableEq ι] in
theorem pure_tensor_row (x : ι → ℂ) (n : ℕ) :
    tensorPowerMat (vecProj x) n = vecProj (wordVec x n) := by
  ext a b
  simp only [tensorPowerMat_apply,vecProj,vecMulVec_apply,wordVec,
    Finset.prod_mul_distrib, Pi.star_apply,RCLike.star_def,map_prod]

theorem pure_pair_power_memory [Nonempty ι] (x : Fin 2 → ι → ℂ) (n : ℕ) :
    ViaMemory 2 (fun i => tensorPowerMat (vecProj (x i)) n)
      (fun i => tensorPowerMat (vecProj (x i)) n) := by
  apply (memory_rank_iff _ _ _).mpr
  simpa only [Fintype.card_fin,pure_tensor_row] using
    pure_family_rank (fun i => wordVec (x i) n)

end QuantumCommon
