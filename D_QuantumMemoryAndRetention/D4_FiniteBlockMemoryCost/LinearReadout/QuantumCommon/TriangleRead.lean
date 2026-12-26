import QuantumCommon.ReadoutBinary

/-! Realizing classical postprocessing as a measurement on a two-dimensional output. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I O F : Type} [Fintype I] [Fintype O]

theorem triangle_measure (V : Matrix O (Fin 2) ℂ) (k : I → O → ℝ)
    (hV : Vᴴ * V = 1) (hk : ∀ i t, 0 ≤ k i t) (hs : ∀ t, ∑ i, k i t = 1) :
    ∃ M : I → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (M i).PosSemidef) ∧
      ∑ i, M i = 1 ∧ ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (i : I),
        testRow M P i = ∑ t, k i t * ((V * P * Vᴴ) t t).re := by
  classical
  let D := fun i => diagonal (fun t => (k i t:ℂ))
  have hd : ∑ i, D i = 1 := by
    ext t s
    by_cases h : t = s
    · subst s
      simp only [Matrix.sum_apply, D, diagonal_apply_eq, ← Complex.ofReal_sum, hs,
        Complex.ofReal_one, Matrix.one_apply_eq]
    · simp [D, Matrix.sum_apply, h]
  refine ⟨fun i => Vᴴ * D i * V, ?_, ?_, ?_⟩
  · exact fun i => (Matrix.PosSemidef.diagonal
      (fun t => show (0:ℂ) ≤ (k i t:ℂ) by exact_mod_cast hk i t)).conjTranspose_mul_mul_same V
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hd, Matrix.mul_one, hV]
  · intro P i
    unfold testRow
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm Vᴴ, Matrix.mul_assoc]
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem triangle_private (k : I → ℝ) (hk : ∀ i, 0 ≤ k i) (hs : ∑ i, k i = 1) :
    ∃ M : I → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (M i).PosSemidef) ∧
      ∑ i, M i = 1 ∧ ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (i : I),
        testRow M P i = k i * P.trace.re := by
  refine ⟨fun i => (k i:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    fun i => Matrix.PosSemidef.one.smul (by exact_mod_cast hk i),?_,?_⟩
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  · intro P i
    simp only [testRow, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem triangle_embed (w : F → ℂ) : ∃ L : Matrix (Fin 2) F ℂ, Lᴴ * L = vecProj w := by
  refine ⟨Matrix.of fun i j => if i = 0 then star (w j) else 0,?_⟩
  ext i j
  simp [Matrix.mul_apply, vecProj_apply]

end QuantumCommon
