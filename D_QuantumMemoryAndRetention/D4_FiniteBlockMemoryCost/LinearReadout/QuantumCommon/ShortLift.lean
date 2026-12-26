import QuantumCommon.SupportExact
import QuantumCommon.PeakInverse
import QuantumCommon.PairedAux

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

variable {Y S : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {C R : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

/-- A lossless scheme transfers to the two shorted operators on the
common range, with no change in quantum dimension. -/
theorem memory_shorted_transfer {r : ℕ} [NeZero d] [NeZero r]
    {T : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin r) ℂ}
    {F : Fin 2 → Matrix (Fin d) (Fin r) ℂ} (hy : ∀ i, (Y i).PosSemidef)
    (hv : Vᴴ * V = 1) (hf : ∀ i, Y i * F i = V)
    (hw : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x)
    (ht : ∀ i, isLayerShort (Y i) V (T i)) (h : ViaMemory k Y Y) : ViaMemory k T T := by
  obtain ⟨S,hs⟩ := layer_support_pair Y hy
  have hp (i) : S i * V = V := by
    calc
      _ = S i * (Y i * F i) := by rw [hf]
      _ = V := by rw [← Matrix.mul_assoc,(hs i).2.1,hf]
  have ha : pairedLayer Y S (fun _ => V) F 1 := by
    refine ⟨hs,hv,hp 1,hf,?_,?_⟩
    · simp only [Matrix.mul_assoc,hp,one_smul]
    · intro W hW
      rw [one_smul] at hW
      rw [← Matrix.mul_assoc]
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec]
      apply (layer_intersection hs hw).2.2
      rw [mulVec_mulVec,hW]
  apply (memory_shorted_iff hy hv hf ht).mpr
  exact (memory_rank_iff _ _ _).mpr (paired_rank hy ha h)

theorem joint_shorted_transfer {r : ℕ} [NeZero d] [NeZero a] [NeZero r]
    {T : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin r) ℂ}
    {F : Fin 2 → Matrix (Fin d) (Fin r) ℂ} (hy : ∀ i, (Y i).PosSemidef)
    (hv : Vᴴ * V = 1) (hf : ∀ i, Y i * F i = V)
    (hw : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x)
    (ht : ∀ i, isLayerShort (Y i) V (T i))
    (hd : ∀ i, (C i).PosSemidef) (hn : C 0 * C 1 ≠ 0)
    (h : ViaMemory k (fun i => Y i ⊗ₖ C i) (fun i => Y i ⊗ₖ C i)) :
    ViaMemory k T T :=
  memory_shorted_transfer hy hv hf hw ht (binary_psd_cancel hy hd hn h)

end QuantumCommon
