import ReturnImage

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

theorem kraus_mem_range (Φ : CPTPMap ι ο) {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (k : Fin Φ.krausLen) {v : ι → ℂ} (hv : v ∈ LinearMap.range A.mulVecLin) :
    Φ.kraus k *ᵥ v ∈ LinearMap.range (Φ.apply A).mulVecLin := by
  by_cases hz : v = 0
  · rw [hz, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨c, hc, hdom⟩ := exists_pos_smul_vecProj_le_of_mem_range ha hv hz
  have hconj := loewnerLE_conjTranspose_mul_mul hdom (Φ.kraus k)
  rw [Matrix.mul_smul, Matrix.smul_mul, vecProj, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at hconj
  apply mem_range_of_pos_smul_vecProj_le (Φ.apply_posSemidef ha) hc
  apply loewnerLE_trans hconj
  rw [loewnerLE_iff_le, CPTPMap.apply, CPMap.apply]
  exact Finset.single_le_sum
    (f := fun t => Φ.kraus t * A * (Φ.kraus t)ᴴ)
    (fun t _ => Matrix.nonneg_iff_posSemidef.mpr (ha.mul_mul_conjTranspose_same _))
    (Finset.mem_univ k)


variable {d : ℕ}
theorem center_projection (W : Submodule ℂ (Fin d → ℂ)) :
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, Qᴴ = Q ∧
      (∀ v, Q *ᵥ v ∈ W) ∧ ∀ v ∈ W, Q *ᵥ v = v := by
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    W.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  obtain ⟨Q,hQ⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have hq (v : Fin d → ℂ) :
      Q *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) := by
    exact congrArg WithLp.ofLp (LinearMap.congr_fun hQ (WithLp.toLp 2 v))
  refine ⟨Q,?_,?_,?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hQ]
    exact V.starProjection_isSymmetric.adjoint_eq
  · intro v
    rw [hq]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
  · intro v hv
    have hm : WithLp.toLp 2 v ∈ V := hv
    rw [hq,V.starProjection_eq_self_iff.mpr hm]
 
theorem auxiliary_intersection {d : ℕ} {I : Type} {Y : I → Space d}
    (common : ∃ x, x ≠ 0 ∧ ∀ i, x ∈ LinearMap.range (Y i).mulVecLin) :
    ∃ r : ℕ, 0 < r ∧ ∃ (V : Matrix (Fin d) (Fin r) ℂ) (F : I → Matrix (Fin d) (Fin r) ℂ),
      Vᴴ * V = 1 ∧ (∀ i, Y i * F i = V) ∧
      ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x := by
  let W : Submodule ℂ (Fin d → ℂ) := ⨅ i, LinearMap.range (Y i).mulVecLin
  have hw (x) : x ∈ W ↔ ∀ i, ∃ z, Y i *ᵥ z = x := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_range, Matrix.mulVecLin_apply]
  obtain ⟨Q,_,hm,hf⟩ := center_projection W
  obtain ⟨r,V,R,hv,dec,pr⟩ := gap_range Q
  obtain ⟨x,hx,hxy⟩ := common
  have hr : 0 < r := by
    by_contra! h
    have e : r = 0 := by omega
    subst r
    have hz : V = 0 := by ext i j; exact Fin.elim0 j
    have he := hf x ((hw x).mpr hxy)
    rw [dec,hz,Matrix.zero_mul,Matrix.zero_mulVec] at he
    exact hx he.symm
  let D := Rᴴ * (R * Rᴴ)⁻¹
  have hr' : (R * Rᴴ).PosDef := by simpa using pr 1 PosDef.one
  have hd : Q * D = V := by
    rw [dec,Matrix.mul_assoc]
    unfold D
    rw [← Matrix.mul_assoc R Rᴴ _,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hr'.isUnit),
      Matrix.mul_one]
  have hc (i : I) (j : Fin r) : ∃ z, Y i *ᵥ z = Vᵀ j := by
    have ht := hm (D *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_mulVec,hd,Matrix.mulVec_single_one] at ht
    exact (hw _).mp ht i
  choose Z hZ using hc
  refine ⟨r,hr,V,fun i => Matrix.of fun a j => Z i j a,hv,?_,?_⟩
  · intro i
    ext a j
    exact congrFun (hZ i j) a
  · intro y hy
    have h := hf y ((hw y).mpr hy)
    calc
      _ = V *ᵥ (Vᴴ *ᵥ (Q *ᵥ y)) := by rw [h]
      _ = Q *ᵥ y := by
        rw [dec,← mulVec_mulVec y V R,mulVec_mulVec _ Vᴴ V,hv,one_mulVec,mulVec_mulVec]
      _ = y := h

end LieMemory
