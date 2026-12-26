import QuantumCommon.LossBasisEnd
import QuantumCommon.GapSource

/-! A strict midpoint bound for a prescribed shorted pair. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {d r : ℕ} {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}

/-- The compressed rows retain their actual masses. -/
theorem short_pair_trace_le_one (hx : ∀ i, IsQuantumState (X i)) (ha : shortPair X A)
    (i : Fin 2) : (A i).trace.re ≤ 1 := by
  obtain ⟨_, J, hj, _, ho⟩ := ha
  have h := loewnerLE_trace_re ((loewnerLE_iff_le _ _).mpr ((ho i (A i)).mpr le_rfl))
  rwa [trace_mul_comm, ← Matrix.mul_assoc, hj, Matrix.one_mul, (hx i).2, Complex.one_re] at h

/-- For distinct faithful rows the midpoint profile is strictly below
the arithmetic mean of their traces, with no normalization assumption. -/
theorem gap_profile_midpoint_lt {E : Type} [Fintype E] [DecidableEq E]
    {P Q : Matrix E E ℂ} (hp : P.PosDef) (hq : Q.PosDef) (hne : P ≠ Q) :
    commonProfile P Q (1/2) < (P.trace.re + Q.trace.re) / 2 := by
  obtain ⟨v, w, z, hv, hw, hP, hQ, hs⟩ := gap_source hp hq
  have ht (i) : (vecProj (v i)).trace = 1 := (vecProj_isQuantumState (hv i)).2
  have htr (a : E → ℝ) :
      (∑ i, (a i : ℂ) • vecProj (v i)).trace.re = ∑ i, a i := by
    simp only [trace_sum, trace_smul, smul_eq_mul, ht, mul_one, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! hz
    exact hne (by rw [hP, hQ]; simp only [hz, Real.exp_zero, mul_one])
  obtain ⟨i, hi⟩ := hn
  have hi' : 1 - exp (1/2 * z i) ≠ 0 := by
    intro hz
    have hh := Real.exp_injective ((sub_eq_zero.mp hz).symm.trans Real.exp_zero.symm)
    exact hi (by linarith)
  have hpos : 0 < ∑ j, w j * (1 - exp (1/2 * z j)) ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero hi')⟩
  have he (j) : w j * (1 - exp (1/2 * z j)) ^ 2 =
      w j + w j * exp (z j) - 2 * (w j * exp (1/2 * z j)) := by
    have h : exp (1/2 * z j) ^ 2 = exp (z j) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [sub_sq, h]
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hpos
  rw [← hs (1/2) (by constructor <;> norm_num), hP, hQ, htr, htr]
  linarith

/-- Noncommutativity of the prescribed shorted rows implies a strict
midpoint bound even when the original states have different supports. -/
theorem short_profile_strict (hx : ∀ i, IsQuantumState (X i)) (ha : shortPair X A)
    (hne : A 0 * A 1 ≠ A 1 * A 0) : commonProfile (A 0) (A 1) (1/2) < 1 := by
  have h : A 0 ≠ A 1 := by
    intro he
    exact hne (by rw [he])
  refine (gap_profile_midpoint_lt (ha.1 0) (ha.1 1) h).trans_le ?_
  linarith [short_pair_trace_le_one hx ha 0, short_pair_trace_le_one hx ha 1]

end QuantumCommon
