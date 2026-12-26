import QuantumCommon.PairedEnd

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
open scoped Kronecker
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

/-- Quantification over all concrete finite Kraus representations. -/
theorem shorted_branch_lower [NeZero d] {r n a : ℕ}
    (Y T : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hy : ∀ i, (Y i).PosSemidef)
    (V : Matrix (Fin d) (Fin r) ℂ) (hv : Vᴴ * V = 1)
    (hw : ∀ x, (∃ w, V *ᵥ w = x) ↔ (∀ i, ∃ z, Y i *ᵥ z = x))
    (ht : ∀ i, isLayerShort (Y i) V (T i)) (hne : T 0 * T 1 ≠ T 1 * T 0)
    (D : Experiment 2 a) (hd : IsPairwiseNonOrthogonal D)
    (Φ : BlockDiagMemory.CPTPMap ((Fin n → Fin d) × Fin a) ((Fin n → Fin d) × Fin a))
    (h : ∀ i, Φ.apply (tensorPowerMat (Y i) n ⊗ₖ D i) = tensorPowerMat (Y i) n ⊗ₖ D i) :
    ∃ j, n+1 ≤ (Φ.kraus j).rank := by
  let _ : NeZero a := ⟨hd.1.ne'⟩
  by_contra! hz
  have hr : RankExact n (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) n ⊗ₖ D i) :=
    ⟨Φ,fun j => Nat.le_of_lt_succ (hz j),h⟩
  exact (Nat.not_succ_le_self n) (shorted_memory_lower Y T hy V hv hw ht hne D hd
    ((memory_rank_iff _ _ _).mpr hr))

end QuantumCommon
