import QuantumCommon.JdInitial
import QuantumCommon.JdInitialMeet

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def jdInitialWord (A : Fin k → Sq I) : Sq (Fin k → I) :=
  Matrix.of fun x y => ∏ j, A j (x j) (y j)

omit [DecidableEq I] in
theorem jdInitial_word_mul (A B : Fin k → Sq I) :
    jdInitialWord A * jdInitialWord B = jdInitialWord (fun j => A j * B j) := by
  ext x y : 1
  simp only [jdInitialWord, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j t => A j (x j) t * B j t (y j))).symm

omit [Fintype I] [DecidableEq I] in
theorem jdInitial_word_star (A : Fin k → Sq I) :
    (jdInitialWord A)ᴴ = jdInitialWord (fun j => (A j)ᴴ) := by
  ext x y : 1
  simp only [jdInitialWord, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_prod]

theorem jdInitial_word_pos (A : Fin k → Sq I) (ha : ∀ i, 0 ≤ A i) :
    0 ≤ jdInitialWord A := by
  choose B hb using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha i)
  have h : A = fun i => (B i)ᴴ * B i := funext hb
  rw [h,← jdInitial_word_mul,← jdInitial_word_star]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

theorem jdInitial_word_prod {n : ℕ} (A : Fin n → Fin k → Sq I) :
    (List.ofFn (fun i => jdInitialWord (A i))).prod =
      jdInitialWord (fun j => (List.ofFn (fun i => A i j)).prod) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact (tensorPowerMat_one (idx := I) k).symm
  | succ n ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    rw [ih (fun i => A i.succ),jdInitial_word_mul]

theorem jdInitial_word_single (P : Sq I) (j : Fin k) :
    (List.ofFn (fun i : Fin k => if i = j then P else 1)).prod = P := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ,List.prod_cons,ite_true,Fin.succ_ne_zero,ite_false]
      simp
    | succ j =>
      simp only [List.ofFn_succ,List.prod_cons,Ne.symm (Fin.succ_ne_zero j),ite_false,Matrix.one_mul,
        Fin.succ_inj]
      exact ih j

/-- Apply a single matrix in the designated slot. -/
def jdInitialSlot (P : Sq I) (i : Fin k) : Sq (Fin k → I) :=
  jdInitialWord fun j => if i = j then P else 1

theorem jdInitial_slot_prod (P : Sq I) (k : ℕ) :
    (List.ofFn (fun i : Fin k => jdInitialSlot P i)).prod = tensorPowerMat P k := by
  unfold jdInitialSlot
  rw [jdInitial_word_prod (fun i j : Fin k => if i = j then P else 1)]
  simp only [jdInitial_word_single]
  rfl

end QuantumCommon
