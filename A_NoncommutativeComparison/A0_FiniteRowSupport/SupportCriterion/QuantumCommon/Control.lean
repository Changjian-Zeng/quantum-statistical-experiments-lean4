import QuantumCommon.EffectTensor

/-! Binary selection on a fresh copy, as a single trace-preserving map. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {ι ο β : Type} [Fintype ι] [Fintype ο] [Fintype β]

omit [Fintype ο] in
theorem extendRow_output (K : Matrix ο ι ℂ) (s : β → ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix β β ℂ) :
    extendRow K s * (A ⊗ₖ B) * (extendRow K s)ᴴ =
      ((s ᵥ* B) ⬝ᵥ star s) • (K * A * Kᴴ) := by
  rw [extendRow_mul]
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
    extendRow, of_apply, conjTranspose_apply, star_mul, dotProduct, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem effect_trace_sum (S B : Matrix β β ℂ) :
    (∑ r, (S r ᵥ* B) ⬝ᵥ star (S r)) = (Sᴴ * S * B).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.diag_apply, Matrix.mul_apply, vecMul, dotProduct,
    Pi.star_apply, Matrix.conjTranspose_apply]

variable [DecidableEq ι] [DecidableEq ο] [DecidableEq β]

def weightedBranch (Φ : CPTPMap ι ο) (S : Matrix β β ℂ) : CPMap (ι × β) ο where
  krausLen := Fintype.card (Fin Φ.krausLen × β)
  kraus t := let r := (Fintype.equivFin (Fin Φ.krausLen × β)).symm t
             extendRow (Φ.kraus r.1) (S r.2)

theorem weightedBranch_sum (Φ : CPTPMap ι ο) (S : Matrix β β ℂ) :
    (weightedBranch Φ S).krausSum = (1 : Matrix ι ι ℂ) ⊗ₖ (Sᴴ * S) := by
  unfold CPMap.krausSum weightedBranch
  dsimp only
  rw [← (Fintype.equivFin (Fin Φ.krausLen × β)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, extendRow_sq]
  rw [← Φ.trace_preserving]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, kronecker_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem weightedBranch_apply (Φ : CPTPMap ι ο) (S : Matrix β β ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix β β ℂ) :
    (weightedBranch Φ S).apply (A ⊗ₖ B) = (Sᴴ * S * B).trace • Φ.apply A := by
  unfold CPMap.apply weightedBranch
  dsimp only
  rw [← (Fintype.equivFin (Fin Φ.krausLen × β)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, extendRow_output,
    ← Finset.sum_smul, effect_trace_sum, ← Finset.smul_sum]
  rfl

theorem merge_cp_branches (Φ Ψ : CPMap ι ο) (h : Φ.krausSum + Ψ.krausSum = 1) :
    ∃ Λ : CPTPMap ι ο, ∀ A, Λ.apply A = Φ.apply A + Ψ.apply A := by
  let K : Fin (Φ.krausLen + Ψ.krausLen) → Matrix ο ι ℂ := Fin.addCases Φ.kraus Ψ.kraus
  have hk : ∑ i, (K i)ᴴ * K i = 1 := by
    rw [Fin.sum_univ_add]
    simpa only [K, Fin.addCases_left, Fin.addCases_right, CPMap.krausSum] using h
  refine ⟨⟨⟨_,K⟩,hk⟩,fun A => ?_⟩
  change ∑ i, K i * A * (K i)ᴴ = _
  rw [Fin.sum_univ_add]
  simp only [K, Fin.addCases_left, Fin.addCases_right, CPMap.apply]

theorem physical_switch (Φ Ψ : CPTPMap ι ο) {E : Matrix β β ℂ}
    (he : E.PosSemidef) (hf : (1-E).PosSemidef) :
    ∃ Λ : CPTPMap (ι × β) ο, ∀ A B, Λ.apply (A ⊗ₖ B) =
      (E * B).trace • Φ.apply A + ((1-E) * B).trace • Ψ.apply A := by
  have hs {D : Matrix β β ℂ} (h : D.PosSemidef) : (CFC.sqrt D)ᴴ * CFC.sqrt D = D := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self D h.nonneg
  have ht : (weightedBranch Φ (CFC.sqrt E)).krausSum +
      (weightedBranch Ψ (CFC.sqrt (1-E))).krausSum = 1 := by
    rw [weightedBranch_sum, weightedBranch_sum, hs he, hs hf,
      ← Matrix.kronecker_add, add_sub_cancel, one_kronecker_one]
  obtain ⟨Λ,hΛ⟩ := merge_cp_branches _ _ ht
  exact ⟨Λ,fun A B => by rw [hΛ,weightedBranch_apply,weightedBranch_apply,hs he,hs hf]⟩

end QuantumCommon
