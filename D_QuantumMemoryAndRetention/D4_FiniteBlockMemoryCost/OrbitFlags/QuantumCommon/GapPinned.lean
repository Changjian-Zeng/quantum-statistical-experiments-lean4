import QuantumCommon.LossBasisEnd

namespace QuantumCommon
open Matrix
open BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {d r : ℕ} {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}

/-- Recover solutions of the two row equations for the prescribed shorted pair. -/
theorem short_pair_solution (hx : ∀ i, (X i).PosSemidef) (h : shortPair X A) :
    ∃ (J : Matrix (Fin d) (Fin r) ℂ) (F : Fin 2 → Matrix (Fin d) (Fin r) ℂ),
      Jᴴ * J = 1 ∧ (∀ i, X i * F i = J) ∧
      (∀ x, (∀ i, ∃ z, X i *ᵥ z = x) → J *ᵥ (Jᴴ *ᵥ x) = x) ∧
      A = fun i => (Jᴴ * F i)⁻¹ := by
  obtain ⟨_, J, hj, hw, ha⟩ := h
  have hz (i : Fin 2) (j : Fin r) : ∃ z, X i *ᵥ z = Jᵀ j := by
    refine (hw _).mp ⟨Pi.single j 1, ?_⟩ i
    rw [Matrix.mulVec_single_one]
    rfl
  choose Z hZ using hz
  let F := fun i => Matrix.of fun t j => Z i j t
  have hf (i) : X i * F i = J := by
    ext t j
    exact congrFun (hZ i j) t
  refine ⟨J, F, hj, hf, ?_, ?_⟩
  · intro x hxc
    obtain ⟨u, rfl⟩ := (hw x).mpr hxc
    rw [mulVec_mulVec _ Jᴴ J, hj, one_mulVec]
  · funext i
    have ho (M) := (ha i M).symm.trans (shorted_order_iff (hx i) (hf i) (loss_isometry_inj hj))
    exact le_antisymm ((ho _).mp le_rfl) ((ho _).mpr le_rfl)

/-- Shorted pairs on both sides can be fixed before the block lengths,
auxiliary, and physical protocol are specified. -/
theorem gap_pinned {e a s n m k : ℕ} [NeZero e] [NeZero a] [NeZero r]
    {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}
    {B : Fin 2 → Matrix (Fin s) (Fin s) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hA : shortPair X A) (hB : shortPair Y B)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    sharedFactor k n m A B := by
  obtain ⟨J, F, hj, hf, hw, rfl⟩ := short_pair_solution hx hA
  obtain ⟨L, G, hl, hg, ht, rfl⟩ := short_pair_solution hy hB
  exact memory_short_transfer hx hy hd hn hj hf hw hl hg ht h

end QuantumCommon
