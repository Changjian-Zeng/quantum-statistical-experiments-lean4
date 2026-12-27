import DirectionalCalibration

namespace CentralTargetRates
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped Kronecker

variable {I J G H T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  {X : T → Sq I} {Y V : T → Sq J} {W : T → Sq G} {Z : T → Sq H}
  {a b b₀ n k r : ℕ}

theorem trim_parallel (hr : Exact (fun i => tensorPowerMat (X i) r) W)
    (hn : Exact (fun i => tensorPowerMat (X i) n) Z) :
    Exact (fun i => tensorPowerMat (X i) (r+n)) (fun i => W i ⊗ₖ Z i) := by
  obtain ⟨Φ,hΦ⟩ := exact_kron hr hn
  refine ⟨relabel (splitWord I r n) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_split,relabel_apply,hΦ]
  rfl

theorem report_block (hr : Exact (fun i => tensorPowerMat (X i) r) W) (b₀ n : ℕ) :
    Exact (fun i => tensorPowerMat (X i) (r+(b₀+n)))
      (fun i => W i ⊗ₖ (tensorPowerMat (X i) b₀ ⊗ₖ tensorPowerMat (X i) n)) :=
  trim_parallel hr (trim_parallel (exact_id _) (exact_id _))

theorem report_states (hx : ∀ i, IsQuantumState (X i))
    (hr : Exact (fun i => tensorPowerMat (X i) r) W) (b₀ n : ℕ) :
    ∀ i, IsQuantumState (W i ⊗ₖ (tensorPowerMat (X i) b₀ ⊗ₖ tensorPowerMat (X i) n)) := by
  obtain ⟨Φ,hΦ⟩ := report_block hr b₀ n
  intro i
  dsimp only at hΦ
  rw [← hΦ i]
  exact Φ.apply_isQuantumState (tensorPowerMat_isQuantumState (hx i) _)

theorem close_blocks (_hx : ∀ i, IsQuantumState (X i))
    (hr : Exact (fun i => tensorPowerMat (X i) r) W)
    (he : Exact (fun i => tensorPowerMat (X i) b ⊗ₖ
      (W i ⊗ₖ (tensorPowerMat (X i) b₀ ⊗ₖ tensorPowerMat (X i) n)))
      (fun i => tensorPowerMat (V i) k))
    (hf : Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) k)
      (fun i => tensorPowerMat (Y i) k)) :
    plainBlocks X Y (a+((b+b₀)+(r+n))) k := by
  rw [show (b+b₀)+(r+n) = b+(r+(b₀+n)) by omega]
  exact exact_trans (trim_parallel (exact_id _)
    (exact_trans (trim_parallel (exact_id _) (report_block hr b₀ n)) he)) hf

end CentralTargetRates
