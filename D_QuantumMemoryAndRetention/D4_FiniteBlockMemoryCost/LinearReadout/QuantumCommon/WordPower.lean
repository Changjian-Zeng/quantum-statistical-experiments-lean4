import Tensor
import QuantumCommon.Transport
import QuantumCommon.PositiveOrder

/-! Coordinate changes for tensor powers of a statistical experiment.
The recursive tensor product uses the first letter as its left factor. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Every finite word, including the empty word, has a recursive coordinate. -/
def recursiveWord (I : Type) : (n : ℕ) → (Fin n → I) ≃ QCert.IxPow I n
  | 0 => (show (Fin 0 → I) ≃ Unit from Equiv.ofUnique _ _)
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm.trans
      ((Equiv.refl I).prodCongr (recursiveWord I n))

theorem tpow_word {I : Type} (A : QCert.Sq I) (n : ℕ) :
    (QCert.tpow A n).submatrix (recursiveWord I n) (recursiveWord I n) =
      tensorPowerMat A n := by
  induction n with
  | zero =>
    ext x y
    change (1 : Matrix Unit Unit ℂ) () () = _
    simp [tensorPowerMat_apply]
  | succ n ih =>
    ext x y
    have h := congrArg (fun M => M (fun i : Fin n => x i.succ)
      (fun i : Fin n => y i.succ)) ih
    simp only [submatrix_apply, tensorPowerMat_apply] at h
    rw [tensorPowerMat_apply, Fin.prod_univ_succ]
    change A (x 0) (y 0) * QCert.tpow A n
      (recursiveWord I n (fun i => x i.succ)) (recursiveWord I n (fun i => y i.succ)) = _
    rw [h]

section Positive

variable {I J I' J' τ : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- A basis permutation preserves the full positive cone and complex trace. -/
def positiveReindex (e : I' ≃ I) : PositiveTP I I' where
  act :=
    { toFun := fun A => A.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  positive := fun _ h => h.submatrix e
  trace_eq := fun A => e.sum_comp (fun i => A i i)

theorem positive_relabel_iff (e : I' ≃ I) (f : J' ≃ J)
    (X : τ → Matrix I I ℂ) (Y : τ → Matrix J J ℂ) :
    PositiveExact X Y ↔
      PositiveExact (fun i => (X i).submatrix e e) (fun i => (Y i).submatrix f f) := by
  have undo {K L : Type} (p : L ≃ K) (A : Matrix K K ℂ) :
      (A.submatrix p p).submatrix p.symm p.symm = A := by
    ext i j
    simp
  constructor
  · intro h
    exact positive_exact_trans ⟨positiveReindex e.symm, fun i => undo e (X i)⟩
      (positive_exact_trans h ⟨positiveReindex f, fun _ => rfl⟩)
  · intro h
    exact positive_exact_trans ⟨positiveReindex e, fun _ => rfl⟩
      (positive_exact_trans h ⟨positiveReindex f.symm, fun i => undo f (Y i)⟩)

theorem word_positive_iff (X : τ → QCert.Sq I) (Y : τ → QCert.Sq J) (n m : ℕ) :
    PositiveExact (fun i => QCert.tpow (X i) n) (fun i => QCert.tpow (Y i) m) ↔
      PositiveExact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) := by
  simpa only [tpow_word] using positive_relabel_iff (recursiveWord I n) (recursiveWord J m)
    (fun i => QCert.tpow (X i) n) (fun i => QCert.tpow (Y i) m)

theorem word_exact_iff [DecidableEq I] [DecidableEq J]
    (X : τ → QCert.Sq I) (Y : τ → QCert.Sq J) (n m : ℕ) :
    Exact (fun i => QCert.tpow (X i) n) (fun i => QCert.tpow (Y i) m) ↔
      Exact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) := by
  simpa only [Exact, tpow_word] using common_relabel_iff (recursiveWord I n) (recursiveWord J m)
    (fun i => QCert.tpow (X i) n) (fun i => QCert.tpow (Y i) m)

end Positive

end QuantumCommon

