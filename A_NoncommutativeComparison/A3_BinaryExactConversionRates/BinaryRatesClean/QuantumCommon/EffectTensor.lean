import QuantumCommon.SynthesisCore

/-! A realizable effect can be extended by a discarded register with an
arbitrary positive effect. No assumption of trace preservation is needed here. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {ι ο β τ : Type} [Fintype ι] [Fintype ο] [Fintype β]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {E : Matrix ι ι ℂ}

theorem fits_factor (K : Matrix ο ι ℂ) :
    FitsRows X Y K ↔ ∀ i, ∃ D : Matrix ο ι ℂ, K * X i = Y i * D := by
  classical
  constructor
  · intro h i
    have hc (j : ι) : ∃ u, Y i *ᵥ u = (K * X i)ᵀ j := by
      have hm := h i _ (show X i *ᵥ Pi.single j 1 ∈ LinearMap.range (X i).mulVecLin from ⟨_, rfl⟩)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hm
      exact hm
    choose u hu using hc
    refine ⟨Matrix.of fun i j => u j i, ?_⟩
    ext a b
    exact (congrFun (hu b) a).symm
  · rintro h i _ ⟨v,rfl⟩
    obtain ⟨D,hD⟩ := h i
    refine ⟨D *ᵥ v, ?_⟩
    change Y i *ᵥ (D *ᵥ v) = K *ᵥ (X i *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD]

theorem realized_reindex (he : Realized X Y E) (e : β ≃ ι) :
    Realized (fun i => (X i).submatrix e e) Y (E.submatrix e e) := by
  obtain ⟨p,K,hK,rfl⟩ := he
  refine ⟨p, fun t => (K t).submatrix (Equiv.refl ο) e, ?_, ?_⟩
  · intro t
    apply (fits_factor _).mpr
    intro i
    obtain ⟨D,h⟩ := (fits_factor _).mp (hK t) i
    refine ⟨D.submatrix (Equiv.refl ο) e, ?_⟩
    dsimp only
    rw [submatrix_mul_equiv, h, ← submatrix_mul_equiv _ _ _ (Equiv.refl ο)]
    rfl
  · simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    ext i j
    simp only [Matrix.sum_apply, submatrix_apply]

def extendRow (K : Matrix ο ι ℂ) (s : β → ℂ) : Matrix ο (ι × β) ℂ :=
  Matrix.of fun u x => K u x.1 * s x.2

omit [Fintype ο] in
theorem extendRow_mul (K : Matrix ο ι ℂ) (s : β → ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix β β ℂ) :
    extendRow K s * (A ⊗ₖ B) = extendRow (K * A) (s ᵥ* B) := by
  ext i ⟨a,b⟩
  simp only [Matrix.mul_apply, extendRow, of_apply, Fintype.sum_prod_type,
    kronecker_apply, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem extendRow_fits {K : Matrix ο ι ℂ} (h : FitsRows X Y K)
    (s : β → ℂ) (Z : τ → Matrix β β ℂ) :
    FitsRows (fun i => X i ⊗ₖ Z i) Y (extendRow K s) := by
  apply (fits_factor _).mpr
  intro i
  obtain ⟨D,hd⟩ := (fits_factor _).mp h i
  refine ⟨extendRow D (s ᵥ* Z i), ?_⟩
  rw [extendRow_mul,hd]
  ext k j
  simp only [extendRow, of_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

omit [Fintype ι] [Fintype β] in
theorem extendRow_sq (K : Matrix ο ι ℂ) (s : β → ℂ) :
    (extendRow K s)ᴴ * extendRow K s =
      (Kᴴ * K) ⊗ₖ (vecMulVec (star s) s) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.mul_apply, extendRow, of_apply, kronecker_apply,
    vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem realized_tensor_right [DecidableEq β] (he : Realized X Y E)
    (Z : τ → Matrix β β ℂ) {B : Matrix β β ℂ} (hb : B.PosSemidef) :
    Realized (fun i => X i ⊗ₖ Z i) Y (E ⊗ₖ B) := by
  classical
  obtain ⟨p,K,hK,rfl⟩ := he
  let S := CFC.sqrt B
  have hS : Sᴴ * S = B := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self B hb.nonneg
  let e := Fintype.equivFin (Fin p × β)
  refine ⟨_, fun r => extendRow (K (e.symm r).1) (S (e.symm r).2),
    fun r => extendRow_fits (hK _) _ Z, ?_⟩
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, extendRow_sq]
  rw [← hS]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, kronecker_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem realized_tensor_left [DecidableEq β] (he : Realized X Y E)
    (Z : τ → Matrix β β ℂ) {B : Matrix β β ℂ} (hb : B.PosSemidef) :
    Realized (fun i => Z i ⊗ₖ X i) Y (B ⊗ₖ E) := by
  have flip (A : Matrix ι ι ℂ) (D : Matrix β β ℂ) :
      (A ⊗ₖ D).submatrix (Equiv.prodComm β ι) (Equiv.prodComm β ι) = D ⊗ₖ A := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  have h := realized_reindex (realized_tensor_right he Z hb) (Equiv.prodComm β ι)
  simp only [flip] at h
  exact h

end QuantumCommon
