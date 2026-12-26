import QuantumCommon.IndexDegreeTriple
import QuantumCommon.IndexEntireFrameWordAux

/-! Two-letter relative traces detect ordinary ordered triples for qubits. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {τ : Type} {I : Type} [Fintype I] [DecidableEq I]

theorem indexDegree_word_two {R : Sq I} (hr : R.PosDef) (X : τ → Sq I) (i j : τ) :
    indexWordTrace R X [i,j] = (X i * R⁻¹ * X j).trace := by
  let S := mpow R (1/2)
  let T := mpow R (-1/2)
  obtain ⟨h1,h2,h3,_⟩ := mean_sqrt_products hr
  have hi : T * T = R⁻¹ := by
    apply hr.isUnit.mul_left_cancel
    rw [Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hr.isUnit),← h1]
    unfold T
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (mpow R (1/2)),h2,Matrix.mul_one,h2]
  simp only [indexWordTrace, indexWord, List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Matrix.mul_one,indexRelative]
  change (S * (T * X i * T * (T * X j * T)) * S).trace = _
  have hst : S * T = 1 := h2
  have hts : T * S = 1 := h3
  simp only [← Matrix.mul_assoc,hst,Matrix.one_mul]
  rw [Matrix.mul_assoc _ T S,hts, Matrix.mul_one, Matrix.mul_assoc (X i) T T,hi]

private theorem indexDegree_adjugate_inv {R : Sq (Fin 2)} (hr : State R) :
    R.det • R⁻¹ = 1 - R := by
  have he : R.det • R⁻¹ = R.adjugate := by
    apply hr.1.isUnit.mul_left_cancel
    rw [Matrix.mul_smul,Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hr.1.isUnit),
      Matrix.mul_adjugate]
  have ht : R.trace • (1 : Sq (Fin 2)) - R = R.adjugate := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace,Fin.sum_univ_two,adjugate_fin_two]
  rw [he,← ht,hr.2,one_smul]

variable {X Y : τ → Sq (Fin 2)}

theorem indexDegree_word_formula {R : Sq (Fin 2)} (hr : State R) (X : τ → Sq (Fin 2)) (i j : τ) :
    R.det * indexWordTrace R X [i,j] = (X i * X j).trace - (R * X j * X i).trace := by
  rw [indexDegree_word_two hr.1]
  change R.det • (X i * R⁻¹ * X j).trace = _
  rw [← trace_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, indexDegree_adjugate_inv hr,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub]
  rw [trace_mul_cycle R, Matrix.mul_assoc]

private theorem indexDegree_det_match {U A B : Sq (Fin 2)} (hu : Uᴴ * U = 1)
    (he : A = U * B * Uᴴ) : A.det = B.det := by
  rw [he,det_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]

private theorem indexDegree_pair_anchor (a b : τ) (hne : X a ≠ X b) (h : IndexDegreePairwise X Y)
    (u i : τ) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ X u = U * Y u * Uᴴ ∧ X i = U * Y i * Uᴴ := by
  by_cases he : X u = X i
  · have hm : ∃ t, X u ≠ X t := by
      by_cases e : X u = X a
      · exact ⟨b,e ▸ hne⟩
      · exact ⟨a,e⟩
    obtain ⟨t,ht⟩ := hm
    obtain ⟨U,hu,_,ha,_⟩ := (h u t).2 ht
    exact ⟨U,hu,ha,by rw [← he,← (h u i).1.mp he,ha]⟩
  obtain ⟨U,hu,_,ha,hb⟩ := (h u i).2 he
  exact ⟨U,hu,ha,hb⟩

theorem indexDegree_word_squares (u : τ) (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k))
    (h : IndexDegreePairwise X Y) (i : τ) :
    indexWordTrace (X u) X [i,i] = indexWordTrace (Y u) Y [i,i] := by
  by_cases e : X u = X i
  · rw [indexDegree_word_two (hx u).1,indexDegree_word_two (hy u).1,← e,← (h u i).1.mp e,
      Matrix.mul_nonsing_inv _ ((X u).isUnit_iff_isUnit_det.mp (hx u).1.isUnit),
      Matrix.mul_nonsing_inv _ ((Y u).isUnit_iff_isUnit_det.mp (hy u).1.isUnit),
      Matrix.one_mul, Matrix.one_mul, (hx u).2, (hy u).2]
  obtain ⟨U,hu,_,ha,hb⟩ := (h u i).2 e
  apply mul_left_cancel₀ ((X u).isUnit_iff_isUnit_det.mp (hx u).1.isUnit).ne_zero
  rw [indexDegree_word_formula (hx u), indexDegree_det_match hu ha, indexDegree_word_formula (hy u),
    indexDegree_pair_trace u i e h, ha, hb, indexDegree_unitary_triple hu]

theorem indexDegree_word_triples (u a b : τ) (hne : X a ≠ X b)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k)) (h : IndexDegreePairwise X Y)
    (hw : ∀ l, indexWordTrace (X u) X l = indexWordTrace (Y u) Y l) (i j : τ) :
    (X u * X i * X j).trace = (Y u * Y i * Y j).trace := by
  obtain ⟨U,hu,ha,_⟩ := indexDegree_pair_anchor a b hne h u i
  have he := indexDegree_word_formula (hx u) X j i
  rw [hw, indexDegree_det_match hu ha, indexDegree_word_formula (hy u),
    indexDegree_pair_trace a b hne h] at he
  exact (sub_right_inj.mp he).symm

end QuantumCommon
