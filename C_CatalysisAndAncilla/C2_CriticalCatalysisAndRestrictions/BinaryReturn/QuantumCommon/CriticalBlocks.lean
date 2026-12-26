import QuantumCommon.Reuse
import QuantumCritical.Basic

/-! The same Kraus family acts on every row, including the auxiliary factor. -/
namespace QuantumCommon
open QuantumCritical
variable {h a b c : ℕ}

theorem critical_faithful_iff (X : Experiment h a) :
    IsFaithfulExperiment X ↔ ∀ i, BlockDiagMemory.IsFaithfulState (X i) :=
  zero_faithful_iff X

theorem critical_valid_iff (X : Experiment h a) :
    IsValidExperiment X ↔ ∀ i, BlockDiagMemory.IsQuantumState (X i) :=
  zero_valid_iff X

theorem critical_power_zero (A : Matrix (Fin a) (Fin a) ℂ) (n : ℕ) :
    matTensorPow A n = ZeroInterDuality.matTensorPow A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matTensorPow, ZeroInterDuality.matTensorPow, ih]
    rfl

theorem critical_power_word (A : Matrix (Fin a) (Fin a) ℂ) (n : ℕ) :
    (matTensorPow A n).submatrix (wordIndex a n) (wordIndex a n) =
      BlockDiagMemory.tensorPowerMat A n := by
  rw [critical_power_zero, zero_power_word]

theorem critical_exact_zero (X : Experiment h a) (Y : Experiment h b) :
    ExactConvertible X Y ↔ ZeroInterDuality.ExactConvertible X Y := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩

theorem critical_exp_power (X : Experiment h a) (n : ℕ) :
    expTensorPow X n = ZeroInterDuality.expTensorPow X n :=
  funext fun i => critical_power_zero (X i) n

theorem critical_plain_iff (X : Experiment h a) (Y : Experiment h b) (n m : ℕ) :
    ExactConvertible (expTensorPow X n) (expTensorPow Y m) ↔ plainBlocks X Y n m := by
  rw [critical_exact_zero, critical_exp_power, critical_exp_power]
  exact zero_block_iff X Y n m

theorem critical_fixed_iff (X : Experiment h a) (Y : Experiment h b) (K : Experiment h c)
    (n m : ℕ) :
    CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) K ↔
      fixedBlocks X Y K n m := by
  rw [CatalyticConvertibleWith, critical_exact_zero, critical_exp_power, critical_exp_power]
  exact zero_fixed_iff X Y K n m

theorem critical_aux_iff (X : Experiment h a) (Y : Experiment h b) (n m : ℕ) :
    FaithfulCatalyticConvertible (expTensorPow X n) (expTensorPow Y m) ↔
      ∃ (d : ℕ) (K : Experiment h d), FaithfulAux K ∧ fixedBlocks X Y K n m := by
  unfold FaithfulCatalyticConvertible FaithfulAux
  exact exists_congr fun _ => exists_congr fun K => by
    rw [and_assoc, critical_faithful_iff, critical_fixed_iff]

end QuantumCommon
