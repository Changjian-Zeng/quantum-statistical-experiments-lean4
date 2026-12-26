import QuantumCommon.OrbitPhysicalNormalize

/-! The cyclic subspace of a pure vector gives an exact branch bound
for a Hermitian row and that pure row. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cyclicSpace (P : Matrix ι ι ℂ) (u : ι → ℂ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ (Set.range (fun t : ℕ => (P ^ t) *ᵥ u))

variable {P : Matrix ι ι ℂ} {u : ι → ℂ}

private theorem cyclic_preserved (v : ι → ℂ) (hv : v ∈ cyclicSpace P u) :
    P *ᵥ v ∈ cyclicSpace P u := by
  unfold cyclicSpace at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    exact Submodule.subset_span ⟨t+1,by simp only [pow_succ',Matrix.mulVec_mulVec]⟩
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

/-- Projection onto the cyclic subspace commutes with the Hermitian row. -/
private theorem cyclic_projection (hp : P.IsHermitian) (u : ι → ℂ) :
    ∃ F : Matrix ι ι ℂ, Fᴴ = F ∧ F.rank ≤ Module.finrank ℂ (cyclicSpace P u) ∧
      F * F = F ∧ F * P = P * F ∧ F *ᵥ u = u := by
  let W := cyclicSpace P u
  let V : Submodule ℂ (EuclideanSpace ℂ ι) :=
    W.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  obtain ⟨F,hF⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have h (v : ι → ℂ) :
      F *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun hF (WithLp.toLp 2 v))
  have mem (v : ι → ℂ) : F *ᵥ v ∈ W := by
    rw [h]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
  have fix (v : ι → ℂ) (hv : v ∈ W) : F *ᵥ v = v := by
    have hm : WithLp.toLp 2 v ∈ V := hv
    rw [h,V.starProjection_eq_self_iff.mpr hm]
  have herm : Fᴴ = F := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hF]
    exact V.starProjection_isSymmetric.adjoint_eq
  refine ⟨F,herm,?_,?_,?_,?_⟩
  · apply Submodule.finrank_mono (s := LinearMap.range F.mulVecLin)
    rintro _ ⟨v,rfl⟩
    exact mem v
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact fix _ (mem _)
  · have stable : F * (P * F) = P * F := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec _ P]
      exact fix _ (cyclic_preserved _ (mem _))
    have e := congrArg Matrix.conjTranspose stable
    rw [conjTranspose_mul,conjTranspose_mul,herm,hp.eq,Matrix.mul_assoc,stable] at e
    exact e.symm
  · exact fix _ (Submodule.subset_span ⟨0,by simp only [pow_zero,Matrix.one_mulVec]⟩)

private theorem cyclic_spectral (hp : P.IsHermitian) :
    ∃ E : ι → Matrix ι ι ℂ, (∑ i, E i) = 1 ∧
      (∀ i, (E i).rank ≤ 1) ∧ ∀ i, E i * P = P * E i := by
  let U := hp.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := hp.eigenvectorUnitary.property.1
  have hU' : U * Uᴴ = 1 := hp.eigenvectorUnitary.property.2
  let D := diagonal (fun i => (hp.eigenvalues i : ℂ))
  have hs : P = U * D * Uᴴ := hp.spectral_theorem
  refine ⟨fun i => U * single i i 1 * Uᴴ,?_,?_,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,Matrix.sum_single_one,Matrix.mul_one,hU']
  · intro i
    apply (memory_factor_rank _ _ _).trans
    have h : single i i (1 : ℂ) = vecMulVec (Pi.single i 1) (Pi.single i 1) := by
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
  · intro i
    have hc : single i i 1 * D = D * single i i 1 := by
      ext a b
      rw [show D = diagonal (fun i => (hp.eigenvalues i : ℂ)) by rfl,
        mul_diagonal,diagonal_mul,Matrix.single_apply]
      split
      · rename_i h
        rw [← h.1,← h.2,one_mul,mul_one]
      · rw [zero_mul,mul_zero]
    rw [hs]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
    rw [← Matrix.mul_assoc (single i i 1) D,hc,Matrix.mul_assoc]

/-- The complementary spectral branches annihilate the pure input. -/
theorem cyclic_rank_upper {k : ℕ} (hp : P.IsHermitian) (hu : u ≠ 0)
    (hk : Module.finrank ℂ (cyclicSpace P u) ≤ k) :
    RankExact k ![P,vecProj u] ![P,vecProj u] := by
  obtain ⟨F,hf,hr,hff,hpF,huF⟩ := cyclic_projection hp u
  obtain ⟨E,hs,he,hc⟩ := cyclic_spectral hp
  have hk1 : 1 ≤ k := by
    have hn : F.rank ≠ 0 := by
      intro hz
      have he : LinearMap.range F.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
      have hv : u ∈ LinearMap.range F.mulVecLin := ⟨u,huF⟩
      rw [he,Submodule.mem_bot] at hv
      exact hu hv
    exact (Nat.pos_of_ne_zero hn).trans_le (hr.trans hk)
  let C := 1 - F
  have hcc : C * C = C := by
    simp only [C,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hff,
      sub_self,sub_zero]
  let K : Option ι → Matrix ι ι ℂ
    | none => F
    | some i => C * E i * C
  have hsum : ∑ i, K (some i) = C := by
    change (∑ i, C * E i * C) = C
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_one,hcc]
  have hV : F * vecProj u = vecProj u := by rw [vecProj,mul_vecMulVec,huF]
  have hV' := congrArg Matrix.conjTranspose hV
  rw [conjTranspose_mul,hf,(vecProj_posSemidef _).isHermitian.eq] at hV'
  have hHerm : ∀ j, (![P,vecProj u] j).IsHermitian :=
    Fin.forall_fin_two.mpr ⟨hp,(vecProj_posSemidef u).isHermitian⟩
  apply rankExact_normalize _ K _ _ hHerm
  · rintro (_|i)
    · exact Fin.forall_fin_two.mpr ⟨hpF,hV.trans hV'.symm⟩
    · intro j
      fin_cases j
      · have hCP : Commute C P := by
          change (1 - F) * P = P * (1 - F)
          rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hpF]
        exact (hCP.mul_left (hc i)).mul_left hCP
      · have h1 : C * vecProj u = 0 := by
          rw [show C = 1 - F by rfl,Matrix.sub_mul,Matrix.one_mul,hV,sub_self]
        have h2 : vecProj u * C = 0 := by
          rw [show C = 1 - F by rfl,Matrix.mul_sub,Matrix.mul_one,hV',sub_self]
        change C * E i * C * vecProj u = vecProj u * (C * E i * C)
        rw [Matrix.mul_assoc _ C,h1,Matrix.mul_zero,← Matrix.mul_assoc,
          ← Matrix.mul_assoc,h2,Matrix.zero_mul,Matrix.zero_mul]
  · intro v hv
    by_contra! hz
    have h1 : F *ᵥ v = 0 := hz none
    have h2 : C *ᵥ v = 0 := by
      rw [← hsum,Matrix.sum_mulVec]
      exact Finset.sum_eq_zero (fun i _ => hz (some i))
    simp only [C,Matrix.sub_mulVec,Matrix.one_mulVec,h1,sub_zero] at h2
    exact hv h2
  · rintro (_|i)
    · exact hr.trans hk
    · exact (memory_factor_rank C (E i) C).trans ((he i).trans hk1)

end QuantumCommon
