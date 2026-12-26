import QuantumCommon.Fixed

/-! Fixed-block transport keeps each library's catalyst admissibility criterion. -/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {h a b c : ℕ}

/-- Orthogonal pairs are forbidden, but singular states are allowed. -/
def PairwiseAux (K : Fin h → Matrix (Fin c) (Fin c) ℂ) : Prop :=
  0 < c ∧ (∀ i, IsQuantumState (K i)) ∧ ∀ i j, 0 < (K i * K j).trace.re

/-- Every row has full support on the same nonzero space. -/
def FaithfulAux (K : Fin h → Matrix (Fin c) (Fin c) ℂ) : Prop :=
  0 < c ∧ ∀ i, IsFaithfulState (K i)

theorem zero_pd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    ZeroInterDuality.IsPD M ↔ M.PosDef := by
  constructor
  · intro hM
    have hp := (zero_psd_iff M).mp hM.isPSD
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hM.1
    intro v hv
    rw [Complex.pos_iff]
    exact ⟨hM.2 v hv, (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).2⟩
  · intro hp
    exact ⟨hp.isHermitian, fun v hv => hp.re_dotProduct_pos hv⟩

theorem zero_faithful_iff (K : ZeroInterDuality.Experiment h c) :
    ZeroInterDuality.IsFaithfulExperiment K ↔ ∀ i, BlockDiagMemory.IsFaithfulState (K i) :=
  forall_congr' fun i => and_congr (zero_pd_iff (K i)) Iff.rfl

theorem center_faithful_iff (K : CatalystCenterPetz.Experiment h c) :
    CatalystCenterPetz.IsFaithfulExperiment K ↔ ∀ i, BlockDiagMemory.IsFaithfulState (K i) :=
  zero_faithful_iff K

theorem zero_pairwise_iff (K : ZeroInterDuality.Experiment h c) :
    ZeroInterDuality.IsPairwiseNonOrthogonal K ↔ PairwiseAux K :=
  and_congr Iff.rfl (and_congr (zero_valid_iff K) Iff.rfl)

theorem center_pairwise_iff (K : CatalystCenterPetz.Experiment h c) :
    CatalystCenterPetz.IsPairwiseNonOrthogonal K ↔ PairwiseAux K :=
  zero_pairwise_iff K

/-- A possibly singular auxiliary, chosen for the requested block pair. -/
theorem zero_catalytic_iff (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (n m : ℕ) :
    ZeroInterDuality.CatalyticConvertible (ZeroInterDuality.expTensorPow X n)
      (ZeroInterDuality.expTensorPow Y m) ↔
    ∃ (c : ℕ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ), PairwiseAux K ∧
      Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  unfold ZeroInterDuality.CatalyticConvertible
  exact exists_congr fun _ => exists_congr fun K =>
    and_congr (zero_pairwise_iff K) (zero_fixed_iff X Y K n m)

theorem center_catalytic_iff (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (n m : ℕ) :
    CatalystCenterPetz.CatalyticConvertible (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) ↔
    ∃ (c : ℕ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ), PairwiseAux K ∧
      Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  unfold CatalystCenterPetz.CatalyticConvertible
  exact exists_congr fun _ => exists_congr fun K =>
    and_congr (center_pairwise_iff K) (center_fixed_iff X Y K n m)

/-- Full-support auxiliary chosen for the requested block pair. -/
theorem zero_faithful_catalytic_iff (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (n m : ℕ) :
    ZeroInterDuality.FaithfulCatalyticConvertible (ZeroInterDuality.expTensorPow X n)
      (ZeroInterDuality.expTensorPow Y m) ↔
    ∃ (c : ℕ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ), FaithfulAux K ∧
      Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  unfold ZeroInterDuality.FaithfulCatalyticConvertible FaithfulAux
  exact exists_congr fun _ => exists_congr fun K => by
    rw [and_assoc, zero_faithful_iff, zero_fixed_iff]

theorem center_faithful_catalytic_iff (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (n m : ℕ) :
    CatalystCenterPetz.FaithfulCatalyticConvertible (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) ↔
    ∃ (c : ℕ) (K : Fin h → Matrix (Fin c) (Fin c) ℂ), FaithfulAux K ∧
      Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
        (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  unfold CatalystCenterPetz.FaithfulCatalyticConvertible FaithfulAux
  exact exists_congr fun _ => exists_congr fun K => by
    rw [and_assoc, center_faithful_iff, center_fixed_iff]

end QuantumCommon
