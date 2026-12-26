import QuantumCommon.JdInitialWord

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

omit [DecidableEq I] in
theorem atReturn_trace (V : Fin k → Sq I) :
    (jdInitialWord V).trace = ∏ i, (V i).trace := by
  simp only [Matrix.trace, Matrix.diag, jdInitialWord, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i t => V i t t)).symm

omit [DecidableEq I] [Fintype I] in
theorem atReturn_scale (l : Fin k → ℝ) (V : Fin k → Sq I) :
    (((∏ i, l i : ℝ):ℂ) • jdInitialWord V) = jdInitialWord (fun i => (l i:ℂ) • V i) := by
  ext x y : 1
  simp only [jdInitialWord, Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_prod,Finset.prod_mul_distrib]

omit [DecidableEq I] [Fintype I] in
theorem atReturn_change (A B : Fin k → Sq I) (i : Fin k) (h : ∀ j, j ≠ i → A j = B j) :
    jdInitialWord B - jdInitialWord A =
      jdInitialWord (fun j => if j = i then B i - A i else A j) := by
  ext x y : 1
  simp only [jdInitialWord,Matrix.sub_apply,Matrix.of_apply]
  have e (T : Fin k → Sq I) :
      (∏ j, T j (x j) (y j)) = T i (x i) (y i) *
        ∏ j ∈ Finset.univ.erase i, T j (x j) (y j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have he (T : Fin k → Sq I) (ht : ∀ j, j ≠ i → A j = T j) :
      (∏ j, T j (x j) (y j)) = T i (x i) (y i) *
        ∏ j ∈ Finset.univ.erase i, A j (x j) (y j) := by
    rw [e T]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [ht j (Finset.mem_erase.mp hj).1]
  rw [he B h,e A,he (fun j => if j = i then B i - A i else A j)
    (fun j hj => by simp [hj]),ite_eq_left rfl,Matrix.sub_apply,sub_mul]

theorem atReturn_mono (A B : Fin k → Sq I) (ha : ∀ j, 0 ≤ A j) (h : ∀ j, A j ≤ B j) :
    jdInitialWord A ≤ jdInitialWord B := by
  let T (s : Finset (Fin k)) (j : Fin k) := if j ∈ s then B j else A j
  have step (s : Finset (Fin k)) : jdInitialWord A ≤ jdInitialWord (T s) := by
    induction s using Finset.induction_on with
    | empty => simp [T]
    | @insert i s hi ih =>
      apply ih.trans
      rw [← sub_nonneg, atReturn_change (T s) (T (insert i s)) i (by
        intro j hj
        simp [T,hj])]
      apply jdInitial_word_pos
      intro j
      by_cases hj : j = i
      · subst j
        simpa [T,hi] using sub_nonneg.mpr (h i)
      · simp only [ite_eq_right hj,T]
        split
        · exact (ha j).trans (h j)
        · exact ha j
  simpa [T] using step Finset.univ

end QuantumCommon
