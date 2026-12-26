import QuantumCommon.SupportWord

/-! All products of these three positive rows are nonzero, although a
three-letter product of their support projections vanishes. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

def gapD : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![vecProj ![1, 0, 0], vecProj ![1, 1, 0] + vecProj ![0, 1, 1], vecProj ![1, 0, 2]]

def gapR : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![gapD 0, 1 - (3 : ℂ)⁻¹ • vecProj ![1, -1, 1], (5 : ℂ)⁻¹ • gapD 2]

private def gapFactor : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![1, (3 : ℂ)⁻¹ • ((4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - gapD 1),
    (5 : ℂ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)]

theorem gap_psd (i : Fin 3) : (gapD i).PosSemidef := by
  fin_cases i
  · exact vecProj_posSemidef _
  · exact (vecProj_posSemidef _).add (vecProj_posSemidef _)
  · exact vecProj_posSemidef _

private theorem gap_nonneg (i x y : Fin 3) : 0 ≤ gapD i x y := by
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [gapD, vecProj_apply, Complex.nonneg_iff]

private theorem gap_positive (i : Fin 3) : 0 < gapD i 0 0 := by
  fin_cases i <;> norm_num [gapD, vecProj_apply, Complex.pos_iff]

private theorem gap_product (l : List (Fin 3)) :
    (∀ x y, 0 ≤ (l.map gapD).prod x y) ∧ 0 < (l.map gapD).prod 0 0 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact ⟨fun x y => by rw [Matrix.one_apply]; split <;> simp, by simp⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    constructor
    · intro x y
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (gap_nonneg i x j) (ih.1 j y)
    · rw [Matrix.mul_apply]
      exact (mul_pos (gap_positive i) ih.2).trans_le
        (Finset.single_le_sum (f := fun j => gapD i 0 j * (l.map gapD).prod j 0)
          (fun j _ => mul_nonneg (gap_nonneg i 0 j) (ih.1 j 0)) (Finset.mem_univ 0))

theorem gap_all_words (l : List (Fin 3)) : (l.map gapD).prod ≠ 0 := by
  intro h
  exact (gap_product l).2.ne' (congrArg (fun M => M 0 0) h)

private theorem gap_hermitian (i : Fin 3) : (gapR i).IsHermitian := by
  fin_cases i
  · exact (gap_psd 0).isHermitian
  · change (1 - (3 : ℂ)⁻¹ • vecProj ![1, -1, 1]).IsHermitian
    simp [IsHermitian, (vecProj_isHermitian _).eq]
  · change ((5 : ℂ)⁻¹ • gapD 2).IsHermitian
    simp [IsHermitian, (gap_psd 2).isHermitian.eq]

private theorem gap_two : starRingEnd ℂ (2 : ℂ) = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

set_option maxHeartbeats 800000 in
private theorem gap_left (i : Fin 3) : gapR i * gapD i = gapD i := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [gap_two, gapR, gapD, vecProj_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

set_option maxHeartbeats 800000 in
private theorem gap_right (i : Fin 3) : gapD i * gapFactor i = gapR i := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [gap_two, gapFactor, gapR, gapD, vecProj_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]

theorem gap_support (i : Fin 3) :
    (gapR i).IsHermitian ∧ gapR i * gapD i = gapD i ∧ ∃ A, gapD i * A = gapR i :=
  ⟨gap_hermitian i, gap_left i, gapFactor i, gap_right i⟩

set_option maxHeartbeats 800000 in
theorem gap_kill : gapR 0 * gapR 1 * gapR 2 = 0 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [gapR, gapD, vecProj_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem support_gap :
    (∀ l : List (Fin 3), (l.map gapD).prod ≠ 0) ∧
    supportWord gapD gap_psd [0, 1, 2] 0 = 0 ∧
    supportWord gapD gap_psd [0, 1, 2] 1 ≠ 0 := by
  refine ⟨gap_all_words, ?_, ?_⟩
  · rw [supportWord_zero gap_psd gapR gap_support]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, Matrix.mul_assoc] using gap_kill
  · rw [supportWord_one]
    exact gap_all_words _

end QuantumCommon
