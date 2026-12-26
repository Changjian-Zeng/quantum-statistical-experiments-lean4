import QuantumCommon.Core

/-! Compression to a prefix of a lower triangular matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {F : Type}

private def triangleMask (k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal (fun i => if i ≤ k then (1 : ℂ) else 0)

private theorem triangle_mask_star (k : Fin d) : (triangleMask k)ᴴ = triangleMask k := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases t : i ≤ k <;> simp [triangleMask,t]
  · simp [triangleMask,h,Ne.symm h]

private theorem triangle_mask_sq (k : Fin d) : triangleMask k * triangleMask k = triangleMask k := by
  unfold triangleMask
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ≤ k <;> simp [h]

private theorem triangle_mask_le (k : Fin d) : (1 - triangleMask k).PosSemidef := by
  have he : 1 - triangleMask k =
      diagonal (fun i => if i ≤ k then (0 : ℂ) else 1) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases t : i ≤ k <;> simp [triangleMask, t]
    · simp [triangleMask, h]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases h : i ≤ k <;> simp [h]

private theorem triangle_mask_mul (L : Matrix (Fin d) (Fin d) ℂ)
    (ht : ∀ i j, i < j → L i j = 0) (k : Fin d) :
    triangleMask k * L * triangleMask k = triangleMask k * L := by
  ext i j
  unfold triangleMask
  rw [mul_diagonal, diagonal_mul]
  by_cases h : i ≤ k
  · by_cases g : j ≤ k
    · simp [g]
    · simp [ht i j (lt_of_le_of_lt h (not_le.mp g))]
  · simp [h]

private theorem triangle_mask_bound (L : Matrix (Fin d) (Fin d) ℂ) {α : ℝ}
    (hL : Lᴴ * L ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (k : Fin d) :
    Lᴴ * triangleMask k * L ≤ (α:ℂ) • triangleMask k := by
  have hn := ((triangle_mask_le k).conjTranspose_mul_mul_same L).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,sub_nonneg] at hn
  have h := ((Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (hn.trans hL))).conjTranspose_mul_mul_same (triangleMask k)).nonneg
  have hl := congrArg Matrix.conjTranspose (triangle_mask_mul L ht k)
  simp only [conjTranspose_mul,triangle_mask_star] at hl
  rw [triangle_mask_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, triangle_mask_sq, ← Matrix.mul_assoc, hl, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (triangleMask k) L, triangle_mask_mul L ht,
    ← Matrix.mul_assoc, sub_nonneg] at h
  exact h

private theorem triangle_mask_cols (X : Matrix F (Fin d) ℂ) (k : Fin d) :
    X * triangleMask k * Xᴴ = ∑ i, if i ≤ k then vecProj (Xᵀ i) else 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold triangleMask
  rw [Matrix.mul_diagonal]
  by_cases h : i ≤ k <;> simp [h, vecProj_apply]

theorem triangle_prefix [Fintype F] (X : Matrix F (Fin d) ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    {α : ℝ} (hL : Lᴴ * L ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (k : Fin d) :
    (∑ i, if i ≤ k then vecProj ((X * Lᴴ)ᵀ i) else 0) ≤
      (α:ℂ) • ∑ i, if i ≤ k then vecProj (Xᵀ i) else 0 := by
  rw [← triangle_mask_cols, ← triangle_mask_cols]
  have h := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    (triangle_mask_bound L hL ht k))).mul_mul_conjTranspose_same X).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_nonneg] at h
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h

end QuantumCommon
