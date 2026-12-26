import QuantumCommon.LoopGram

namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

theorem loopX_psd (i : Fin 4) : (loopX i).PosSemidef :=
  (posSemidef_self_mul_conjTranspose (loopV i)).smul
    (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ (6:ℂ)⁻¹)

theorem loopX_trace (i : Fin 4) : (loopX i).trace = 1 := by
  rw [loopX, trace_smul, trace_mul_comm, loop_self, trace_smul, trace_one]
  norm_num

theorem loopX_overlap (i j : Fin 4) :
    (loopX i * loopX j).trace = if i = j then (2:ℂ)⁻¹ else (18:ℂ)⁻¹ := by
  rw [loopX, loopX, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc (loopV i)ᴴ,
    Matrix.mul_assoc _ (loopV j)ᴴ]
  by_cases he : i = j
  · subst j
    rw [loop_self, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul,
      trace_smul, trace_one]
    norm_num
  · simp only [loop_gram, ite_eq_right he, ite_eq_right (Ne.symm he), loopU_unit, trace_one]
    norm_num

theorem loopX_nonorthogonal : QuantumCat.IsPairwiseNonOrthogonal loopX := by
  refine ⟨by decide, fun i => ⟨(zero_psd_iff _).mpr (loopX_psd i), loopX_trace i⟩, ?_⟩
  intro i j
  rw [loopX_overlap]
  split <;> norm_num

private theorem loop_scalar_unit (c : ℂ) (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, ?_⟩
  rw [Matrix.smul_mul, Matrix.one_mul, smul_inv_smul₀ hc]

theorem loop_gram_unit (i j : Fin 4) : IsUnit ((loopV i)ᴴ * loopV j) := by
  rw [loop_gram]
  split
  · exact loop_scalar_unit _ (by norm_num)
  · exact isUnit_iff_exists_inv.mpr ⟨loopU j i, loopU_unit i j⟩

/-- Each word sends the columns at any vertex to the columns at another
vertex, up to an invertible two-dimensional change of coordinates. -/
theorem loopX_word_columns (l : List (Fin 4)) (j : Fin 4) :
    ∃ i, ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U ∧
      (l.map loopX).prod * loopV j = loopV i * U := by
  induction l with
  | nil => exact ⟨j, 1, isUnit_one, by simp⟩
  | cons t l ih =>
    obtain ⟨i, U, hu, he⟩ := ih
    let C := (6:ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hc : IsUnit C := loop_scalar_unit _ (by norm_num)
    refine ⟨t, C * (((loopV t)ᴴ * loopV i) * U), hc.mul ((loop_gram_unit t i).mul hu), ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, he, loopX]
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]

theorem loopX_all_words (l : List (Fin 4)) : (l.map loopX).prod ≠ 0 := by
  obtain ⟨i, U, hu, he⟩ := loopX_word_columns l 0
  intro hz
  rw [hz, Matrix.zero_mul] at he
  obtain ⟨W, hw⟩ := isUnit_iff_exists_inv.mp hu
  have hv : loopV i = 0 := by
    have h := congrArg (fun M => M * W) he.symm
    rwa [Matrix.mul_assoc, hw, Matrix.mul_one, Matrix.zero_mul] at h
  have hn := (loop_gram_unit i i).ne_zero
  exact hn (by rw [hv, Matrix.mul_zero])

end QuantumCommon
