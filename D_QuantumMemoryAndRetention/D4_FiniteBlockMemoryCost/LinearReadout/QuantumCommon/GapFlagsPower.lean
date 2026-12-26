import QuantumCommon.GapFlags

/-! A four-dimensional family with incomparable supports. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

theorem gap_flags_inverse_square {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hx : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0) :
    (∀ i, IsQuantumState (gapFlags X i)) ∧
    (∀ i j, i ≠ j → ¬ LinearMap.range (gapFlags X i).mulVecLin ≤
      LinearMap.range (gapFlags X j).mulVecLin) ∧
    shortPair (gapFlags X) (gapHalf X) ∧
    gapHalf X 0 * gapHalf X 1 ≠ gapHalf X 1 * gapHalf X 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (gapFlags X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (gapFlags X i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1) := by
  have hs := gap_flags_state hx ht
  have ha := gap_flags_short hx
  have hn := gap_half_noncommuting hne
  exact ⟨hs, fun _ _ hij => gap_flags_separate X hij, ha, hn,
    memory_inverse_square hs ha hn⟩

theorem twoPair_flags_inverse_square :
    (∀ i, IsQuantumState (gapFlags twoPair i)) ∧
    (∀ i j, i ≠ j → ¬ LinearMap.range (gapFlags twoPair i).mulVecLin ≤
      LinearMap.range (gapFlags twoPair j).mulVecLin) ∧
    shortPair (gapFlags twoPair) (gapHalf twoPair) ∧
    gapHalf twoPair 0 * gapHalf twoPair 1 ≠ gapHalf twoPair 1 * gapHalf twoPair 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (gapFlags twoPair i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (gapFlags twoPair i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1) :=
  gap_flags_inverse_square twoPair_spec.1 twoPair_spec.2.1 twoPair_noncommuting

end QuantumCommon
