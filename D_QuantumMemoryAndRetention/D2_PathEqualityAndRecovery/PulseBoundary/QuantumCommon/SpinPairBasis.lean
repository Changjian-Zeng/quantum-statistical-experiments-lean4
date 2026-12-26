import QuantumCommon.SpinDiagonalize
import QuantumCommon.SpinAlign

/-! A common basis for a pair of two-dimensional states. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hx : IsQuantumState X) (hy : IsQuantumState Y)

include hx hy in
theorem spin_pair_basis :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (p q c s : ℝ),
      Uᴴ * U = 1 ∧ 0 ≤ p ∧ p ≤ 1/2 ∧ 0 ≤ q ∧ q ≤ 1/2 ∧
      0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧ X = U * spinDiag p 1 * Uᴴ ∧
      Y = U * (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) * Uᴴ := by
  obtain ⟨A,p,ha,hp,hp',he⟩ := spin_diagonalize X hx
  obtain ⟨B,q,hb,hq,hq',hf⟩ := spin_diagonalize Y hy
  obtain ⟨U,c,s,hu,hc,hs,hr,h₁,h₂⟩ := spin_align A B ha hb
  exact ⟨U,p,q,c,s,hu,hp,hp',hq,hq',hc,hs,hr,he.trans (h₁ p),hf.trans (h₂ q)⟩

private theorem spin_extreme {c s : ℝ} (p q : ℝ) (h : c = 0 ∨ s = 0) :
    spinDiag p 1 * (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) =
      (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) * spinDiag p 1 := by
  ext i j
  unfold spinDiag
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : i = j
  · subst j
    exact mul_comm _ _
  · have hz : (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) i j = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rcases h with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp [spinDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, spinBits, spinBit] at he ⊢
    unfold spinDiag at hz
    rw [hz, mul_zero, zero_mul]

include hx hy in
theorem spin_pair_interior (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (p q c s : ℝ),
      Uᴴ * U = 1 ∧ 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
      0 < c ∧ 0 < s ∧ c^2+s^2=1 ∧ X = U * spinDiag p 1 * Uᴴ ∧
      Y = U * (spinBits c s * spinDiag q 1 * (spinBits c s)ᴴ) * Uᴴ := by
  obtain ⟨U,p,q,c,s,hu,hp,hp',hq,hq',hc,hs,hr,he,hf⟩ := spin_pair_basis X Y hx hy
  have hv : (U * spinBits c s)ᴴ * (U * spinBits c s) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul,
      spin_bits_unit hr]
  have hf' : Y = (U * spinBits c s) * spinDiag q 1 * (U * spinBits c s)ᴴ := by
    rw [hf, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hpos : ¬ (c = 0 ∨ s = 0) := by
    intro h
    apply hne
    rw [he, hf, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hu, Matrix.one_mul, Matrix.mul_assoc U (spinDiag p 1), spin_extreme p q h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  refine ⟨U,p,q,c,s,hu,spin_diag_pos hX hp he,lt_of_le_of_ne hp' ?_,
    spin_diag_pos hY hq hf',lt_of_le_of_ne hq' ?_,
    lt_of_le_of_ne hc (fun h => hpos (.inl h.symm)),
    lt_of_le_of_ne hs (fun h => hpos (.inr h.symm)),hr,he,hf⟩
  · intro h
    apply hne
    rw [spin_diag_half hu he h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · intro h
    apply hne
    rw [spin_diag_half hv hf' h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]

end QuantumCommon
