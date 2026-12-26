import QuantumCommon.LossBasisEnd
import QuantumCommon.CarrySelf
import QuantumCommon.AngleLossRange

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {e s n m : ℕ} [NeZero e] [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

theorem memory_short_pair_of_input
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x) (hm : 0 < m)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
      ∃ (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
        (B : Fin 2 → Matrix (Fin s) (Fin s) ℂ),
      shortPair X A ∧ shortPair Y B ∧ sharedFactor k n m A B ∧
      ∀ i, (A i).trace.re ^ n ≤ (B i).trace.re ^ m := by
  obtain ⟨Φ,_,he⟩ := (memory_rank_iff _ _ _).mp h
  exact memory_short_pair hx hy hd hn hc
    (exact_common_range hx hy hd hn hc hm ⟨Φ,he⟩) h

theorem memory_short_self [NeZero d]
    (hx : ∀ i, IsQuantumState (X i))
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x)
    (hne : ∃ i j, ¬ LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (X i) m ⊗ₖ D i)) : m ≤ n := by
  obtain ⟨r,hr,J,F,hj,hf,hw⟩ := common_support_basis hc
  let _ : NeZero r := ⟨hr.ne'⟩
  obtain ⟨b,hb,W,hW,Φ,_,hh⟩ := memory_short_transfer
    (fun i => (hx i).1) (fun i => (hx i).1) hd hn hj hf hw hj hf hw h
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨i,j,hij⟩ := hne
  exact carry_short_self Φ (hx i) hj (hf i) (hf j) hij (hW i) (hh i)

end QuantumCommon
