import QuantumCommon.Reuse
import QuantumCat.IntertwiningChoi

/-! The same Kraus family acts on every row, including the auxiliary factor. -/
namespace QuantumCommon
open QuantumCat
variable {h a b c : ℕ}

theorem cat_faithful_iff (X : Experiment h a) :
    IsFaithfulExperiment X ↔ ∀ i, BlockDiagMemory.IsFaithfulState (X i) :=
  zero_faithful_iff X

theorem cat_valid_iff (X : Experiment h a) :
    IsValidExperiment X ↔ ∀ i, BlockDiagMemory.IsQuantumState (X i) :=
  zero_valid_iff X

theorem cat_power_zero (A : Matrix (Fin a) (Fin a) ℂ) (n : ℕ) :
    matTensorPow A n = ZeroInterDuality.matTensorPow A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matTensorPow, ZeroInterDuality.matTensorPow, ih]
    rfl

theorem cat_power_word (A : Matrix (Fin a) (Fin a) ℂ) (n : ℕ) :
    (matTensorPow A n).submatrix (wordIndex a n) (wordIndex a n) =
      BlockDiagMemory.tensorPowerMat A n := by
  rw [cat_power_zero, zero_power_word]

theorem cat_exact_zero (X : Experiment h a) (Y : Experiment h b) :
    ExactConvertible X Y ↔ ZeroInterDuality.ExactConvertible X Y := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩

theorem cat_exp_power (X : Experiment h a) (n : ℕ) :
    expTensorPow X n = ZeroInterDuality.expTensorPow X n :=
  funext fun i => cat_power_zero (X i) n

theorem cat_plain_iff (X : Experiment h a) (Y : Experiment h b) (n m : ℕ) :
    ExactConvertible (expTensorPow X n) (expTensorPow Y m) ↔ plainBlocks X Y n m := by
  rw [cat_exact_zero, cat_exp_power, cat_exp_power]
  exact zero_block_iff X Y n m

theorem cat_fixed_iff (X : Experiment h a) (Y : Experiment h b) (K : Experiment h c)
    (n m : ℕ) :
    CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) K ↔
      fixedBlocks X Y K n m := by
  rw [CatalyticConvertibleWith, cat_exact_zero, cat_exp_power, cat_exp_power]
  exact zero_fixed_iff X Y K n m

theorem cat_aux_iff (X : Experiment h a) (Y : Experiment h b) (n m : ℕ) :
    FaithfulCatalyticConvertible (expTensorPow X n) (expTensorPow Y m) ↔
      ∃ (d : ℕ) (K : Experiment h d), FaithfulAux K ∧ fixedBlocks X Y K n m := by
  unfold FaithfulCatalyticConvertible FaithfulAux
  exact exists_congr fun _ => exists_congr fun K => by
    rw [and_assoc, cat_faithful_iff, cat_fixed_iff]


theorem cat_pairwise_iff (K : Experiment h c) :
    IsPairwiseNonOrthogonal K ↔ PairwiseAux K :=
  zero_pairwise_iff K

theorem cat_exact_iff (X : Experiment h a) (Y : Experiment h b) :
    ExactConvertible X Y ↔ plainBlocks X Y 1 1 :=
  (exactConvertible_expTensorPow_one_iff X Y).symm.trans (cat_plain_iff X Y 1 1)

private theorem cat_single_pair (X : Experiment h a) (K : Experiment h c) :
    ExactConvertible (expTensor X K) (expTensor (expTensorPow X 1) K) ∧
    ExactConvertible (expTensor (expTensorPow X 1) K) (expTensor X K) := by
  have u : ExactConvertible X (expTensorPow X 1) :=
    ⟨equivCPTP (tensorLeftOneEquiv a).symm, fun i => matTensor_left_one_symm_equiv (X i)⟩
  have v : ExactConvertible (expTensorPow X 1) X :=
    ⟨equivCPTP (tensorLeftOneEquiv a), fun i => matTensor_left_one_equiv (X i)⟩
  exact ⟨u.tensor (.refl K), v.tensor (.refl K)⟩

/-- Insert and remove the one-letter coordinates without changing the auxiliary. -/
theorem cat_single_fixed_iff (X : Experiment h a) (Y : Experiment h b) (K : Experiment h c) :
    CatalyticConvertibleWith X Y K ↔ fixedBlocks X Y K 1 1 := by
  rw [← cat_fixed_iff]
  unfold CatalyticConvertibleWith
  obtain ⟨u, v⟩ := cat_single_pair X K
  obtain ⟨p, q⟩ := cat_single_pair Y K
  exact ⟨fun g => (v.trans g).trans p, fun g => (u.trans g).trans q⟩

end QuantumCommon
