import QuantumCommon.LoopWords
import QuantumCommon.SupportWord

namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable def loopR (i : Fin 4) := (2:ℂ) • loopX i

theorem loopR_support (i : Fin 4) :
    (loopR i).IsHermitian ∧ loopR i * loopX i = loopX i ∧ ∃ A, loopX i * A = loopR i := by
  have h : loopR i * loopV i = loopV i := by
    rw [loopR, loopX, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      loop_self, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    norm_num
  refine ⟨?_, ?_, (2:ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ), ?_⟩
  · rw [IsHermitian, loopR, conjTranspose_smul, (loopX_psd i).isHermitian.eq]
    norm_num
  · rw [loopX, Matrix.mul_smul, ← Matrix.mul_assoc, h]
  · rw [Matrix.mul_smul, Matrix.mul_one, loopR]

theorem loopR_word (l : List (Fin 4)) :
    (l.map loopR).prod = ((2:ℂ)^l.length) • (l.map loopX).prod := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      ih, loopR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

theorem loopR_all_words (l : List (Fin 4)) : (l.map loopR).prod ≠ 0 := by
  rw [loopR_word]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (loopX_all_words l)

theorem loop_support_word_ne (l : List (Fin 4)) : supportWord loopX loopX_psd l 0 ≠ 0 := by
  rw [supportWord_zero loopX_psd loopR loopR_support]
  exact loopR_all_words l

end QuantumCommon
