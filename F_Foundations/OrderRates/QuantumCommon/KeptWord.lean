import QuantumCommon.Reuse
import QuantumCommon.RootRate

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
variable {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
  [DecidableEq I] [DecidableEq J] [DecidableEq κ]
  {A B : Sq I} {C D : Sq J} {K L : Sq κ} {n m : ℕ}

omit [Fintype I] [Fintype κ] [DecidableEq I] [DecidableEq κ] in
theorem relabel_kept_rows (X Y : Sq I) (P Q : Sq κ) (k : ℕ) (i : Fin 2) :
    let e := (recursiveWord I k).prodCongr (Equiv.refl κ)
    (binaryRows (tpow X k ⊗ₖ P) (tpow Y k ⊗ₖ Q) i).submatrix e e =
      tensorPowerMat (binaryRows X Y i) k ⊗ₖ binaryRows P Q i := by
  dsimp only
  rw [← tpow_word]
  fin_cases i <;> rfl

theorem kept_word_iff :
    Exact (binaryRows (tpow A n ⊗ₖ K) (tpow B n ⊗ₖ L))
      (binaryRows (tpow C m ⊗ₖ K) (tpow D m ⊗ₖ L)) ↔
    fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m := by
  simpa only [Exact, fixedBlocks, relabel_kept_rows] using
    common_relabel_iff ((recursiveWord I n).prodCongr (Equiv.refl κ))
      ((recursiveWord J m).prodCongr (Equiv.refl κ))
      (binaryRows (tpow A n ⊗ₖ K) (tpow B n ⊗ₖ L))
      (binaryRows (tpow C m ⊗ₖ K) (tpow D m ⊗ₖ L))

end QuantumCommon
