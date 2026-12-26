import QuantumCommon.IndexDegreeWords
import Entropy

/-! The oriented logarithmic commutator of two qubit relatives vanishes
exactly when the corresponding ordered triple trace is symmetric. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {R A B : Sq (Fin 2)}

private theorem indexDegree_log_line (d : Fin 2 → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ a b : ℝ, 0 < b ∧ ∀ i, Real.log (d i) = a + b * d i := by
  by_cases he : d 0 = d 1
  · refine ⟨Real.log (d 0) - d 0,1,one_pos,?_⟩
    intro i
    fin_cases i <;> simp [he]
  let b := (Real.log (d 1) - Real.log (d 0)) / (d 1 - d 0)
  have hp : 0 < b := by
    rcases lt_or_gt_of_ne he with e|e
    · exact div_pos (sub_pos.mpr (Real.log_lt_log (hd 0) e)) (sub_pos.mpr e)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log (hd 1) e)) (sub_neg.mpr e)
  have hb : b * (d 1 - d 0) = Real.log (d 1) - Real.log (d 0) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  refine ⟨Real.log (d 0) - b * d 0,b,hp,?_⟩
  intro i
  fin_cases i
  · simp
  · change Real.log (d 1) = Real.log (d 0) - b * d 0 + b * d 1
    linarith

theorem indexDegree_log_affine (ha : A.PosDef) :
    ∃ a b : ℝ, 0 < b ∧ mlog A = (a : ℂ) • (1 : Sq (Fin 2)) + (b : ℂ) • A := by
  let U : Sq (Fin 2) := ha.1.eigenvectorUnitary
  let d := ha.1.eigenvalues
  obtain ⟨a,b,hb,he⟩ := indexDegree_log_line d ha.eigenvalues_pos
  have hd : realDiag (fun i => Real.log (d i)) =
      (a : ℂ) • (1 : Sq (Fin 2)) + (b : ℂ) • realDiag d := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [realDiag,he]
    · simp [realDiag, hij]
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self ha.1.eigenvectorUnitary
  have hs : A = U * realDiag d * Uᴴ := spec_eq ha.1
  refine ⟨a,b,hb,?_⟩
  rw [mlog_eq ha.1]
  change U * realDiag (fun i => Real.log (d i)) * Uᴴ = _
  rw [hd, Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,hu,← hs]

private theorem indexDegree_relative_pair (hr : State R) (A B : Sq (Fin 2)) :
    R.det * (R * (indexRelative R A * indexRelative R B)).trace =
      (A * B).trace - (R * B * A).trace := by
  have he := indexDegree_word_formula hr (![A,B] : Fin 2 → Sq (Fin 2)) 0 1
  simp only [indexWordTrace,indexWord,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Matrix.mul_one,trace_mul_cycle (mpow R (1/2)),
    (mean_sqrt_products hr.1).1] at he
  exact he

theorem indexDegree_relative_bracket (hr : State R) (A B : Sq (Fin 2)) :
    R.det * (R * (indexRelative R A * indexRelative R B -
      indexRelative R B * indexRelative R A)).trace =
      (R * A * B).trace - (R * B * A).trace := by
  rw [Matrix.mul_sub, trace_sub, mul_sub, indexDegree_relative_pair hr,
    indexDegree_relative_pair hr, trace_mul_comm B A]
  ring

private theorem indexDegree_affine_bracket (A B : Sq (Fin 2)) (a b c d : ℂ) :
    (a • (1 : Sq (Fin 2)) + b • A) * (c • (1 : Sq (Fin 2)) + d • B) -
    (c • (1 : Sq (Fin 2)) + d • B) * (a • (1 : Sq (Fin 2)) + b • A) =
      (b*d) • (A * B - B * A) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, smul_sub]
  rw [mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b]
  abel

theorem indexDegree_log_bracket (hr : State R) (ha : A.PosDef) (hb : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ R.det * (R * (mlog (indexRelative R A) * mlog (indexRelative R B) -
      mlog (indexRelative R B) * mlog (indexRelative R A))).trace =
        (c : ℂ) * ((R * A * B).trace - (R * B * A).trace) := by
  obtain ⟨a,b,hb',he⟩ := indexDegree_log_affine (indexRelative_pos hr.1 ha)
  obtain ⟨c,d,hd,hf⟩ := indexDegree_log_affine (indexRelative_pos hr.1 hb)
  refine ⟨b*d,mul_pos hb' hd,?_⟩
  rw [he,hf,indexDegree_affine_bracket,Matrix.mul_smul,trace_smul,smul_eq_mul,
    mul_left_comm, indexDegree_relative_bracket hr,Complex.ofReal_mul]

end QuantumCommon
