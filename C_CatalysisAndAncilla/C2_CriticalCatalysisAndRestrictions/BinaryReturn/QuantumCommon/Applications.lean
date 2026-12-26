import QuantumCommon.Policies
import QuantumCommon.Memory

/-! Common finite-block tests for the two imported experiment libraries.
The output-space rank is the unrestricted threshold. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {h a b c : ℕ}

def copies (X : ZeroInterDuality.Experiment h a) (n : ℕ)
    (i : Fin h) := tensorPowerMat (X i) n

def returned (X : ZeroInterDuality.Experiment h a) (n : ℕ)
    (K : ZeroInterDuality.Experiment h c) (i : Fin h) := copies X n i ⊗ₖ K i

theorem copies_valid (X : ZeroInterDuality.Experiment h a)
    (hx : ZeroInterDuality.IsValidExperiment X) (n : ℕ) (i : Fin h) :
    IsQuantumState (copies X n i) :=
  tensorPowerMat_isQuantumState ((zero_valid_iff X).mp hx i) n

theorem returned_valid (X : ZeroInterDuality.Experiment h a)
    (hx : ZeroInterDuality.IsValidExperiment X) (K : ZeroInterDuality.Experiment h c)
    (hK : ∀ i, IsQuantumState (K i)) (n : ℕ) (i : Fin h) :
    IsQuantumState (returned X n K i) := by
  have u := copies_valid X hx n i
  exact ⟨u.1.kronecker (hK i).1, by rw [returned, trace_kronecker, u.2, (hK i).2, one_mul]⟩

theorem ordinary_transport (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (n m : ℕ) :
    ZeroInterDuality.ExactConvertible (ZeroInterDuality.expTensorPow X n) (ZeroInterDuality.expTensorPow Y m) ↔
    CatalystCenterPetz.ExactConvertible (CatalystCenterPetz.expTensorPow X n) (CatalystCenterPetz.expTensorPow Y m) :=
  (zero_block_iff X Y n m).trans (center_block_iff X Y n m).symm

/-- A whole imported n-to-m problem, with arbitrary many hypotheses. -/
theorem ordinary_gram (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (n m : ℕ)
    (hx : ZeroInterDuality.IsValidExperiment X) (hb : 0 < b) :
    ZeroInterDuality.ExactConvertible (ZeroInterDuality.expTensorPow X n) (ZeroInterDuality.expTensorPow Y m) ↔
      StateGram (b^m) (copies X n) (copies Y m) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  refine (zero_block_iff X Y n m).trans ?_
  simpa only [Exact, copies, Fintype.card_fun,Fintype.card_fin] using
    (exact_state_iff (copies X n) (copies Y m) (fun i => (copies_valid X hx n i).1))

/-- Both the delivered system and the returned auxiliary pass through the
same bounded quantum register. No direct bypass is allowed. -/
theorem returned_memory_gram (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (K : ZeroInterDuality.Experiment h c)
    (n m k : ℕ) (hx : ZeroInterDuality.IsValidExperiment X) (hb : 0 < b)
    (hc : 0 < c) (hK : ∀ i, IsQuantumState (K i)) (hk : 1 ≤ k) :
    ViaMemory k (returned X n K) (returned Y m K) ↔
      StateGram k (returned X n K) (returned Y m K) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero c := ⟨hc.ne'⟩
  exact memory_gram_iff _ hk _ _ fun i => (returned_valid X hx K hK n i).1

theorem fixed_gram (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (K : CatalystCenterPetz.Experiment h c)
    (n m : ℕ) (hx : CatalystCenterPetz.IsValidExperiment X) (hb : 0 < b)
    (hc : 0 < c) (hK : ∀ i, IsQuantumState (K i)) :
    CatalystCenterPetz.CatalyticConvertibleWith (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) K ↔
      StateGram (b^m*c) (returned X n K) (returned Y m K) := by
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero c := ⟨hc.ne'⟩
  refine (center_fixed_iff X Y K n m).trans ?_
  have h0 := (zero_valid_iff X).mpr ((center_valid_iff X).mp hx)
  have he := exact_state_iff (returned X n K) (returned Y m K) (fun i => (returned_valid X h0 K hK n i).1)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at he
  exact he

theorem pairwise_gram (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (n m : ℕ)
    (hx : CatalystCenterPetz.IsValidExperiment X) (hb : 0 < b) :
    CatalystCenterPetz.CatalyticConvertible (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) ↔
    ∃ (d : ℕ) (K : CatalystCenterPetz.Experiment h d), PairwiseAux K ∧
      StateGram (b^m*d) (returned X n K) (returned Y m K) := by
  rw [center_catalytic_iff]
  refine exists_congr fun d => exists_congr fun K => and_congr_right fun hK => ?_
  exact (center_fixed_iff X Y K n m).symm.trans (fixed_gram X Y K n m hx hb hK.1 hK.2.1)

theorem faithful_gram (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (n m : ℕ)
    (hx : CatalystCenterPetz.IsValidExperiment X) (hb : 0 < b) :
    CatalystCenterPetz.FaithfulCatalyticConvertible (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) ↔
    ∃ (d : ℕ) (K : CatalystCenterPetz.Experiment h d), FaithfulAux K ∧
      StateGram (b^m*d) (returned X n K) (returned Y m K) := by
  rw [center_faithful_catalytic_iff]
  refine exists_congr fun d => exists_congr fun K => and_congr_right fun hK => ?_
  exact (center_fixed_iff X Y K n m).symm.trans
    (fixed_gram X Y K n m hx hb hK.1 (fun i => (hK.2 i).isQuantumState))

end QuantumCommon
