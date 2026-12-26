import QuantumCommon.GapUniform
import QuantumCommon.WeightCollision

/-! The inverse-square estimate for faithful states and a concrete qubit pair. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {d : ℕ} {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}

theorem short_pair_faithful (hx : ∀ i, (X i).PosDef) : shortPair X X := by
  refine ⟨hx, 1, by simp, ?_, by simp⟩
  intro x
  constructor
  · intro _ i
    refine ⟨(X i)⁻¹ *ᵥ x, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hx i).isUnit), one_mulVec]
  · exact fun _ => ⟨x, one_mulVec _⟩

theorem memory_faithful_inverse_square (hx : ∀ i, (X i).PosDef)
    (ht : ∀ i, (X i).trace = 1) (hne : X 0 * X 1 ≠ X 1 * X 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (X i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1) := by
  have hd : d ≠ 0 := by
    intro hd
    subst d
    apply hne
    ext i
    exact Fin.elim0 i
  let _ : NeZero d := ⟨hd⟩
  exact memory_inverse_square (fun i => ⟨(hx i).posSemidef, ht i⟩) (short_pair_faithful hx) hne

theorem twoPair_inverse_square :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m a : ℕ} [NeZero a]
      {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}, (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => tensorPowerMat (twoPair i) n ⊗ₖ D i)
        (fun i => tensorPowerMat (twoPair i) m ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (k:ℝ)^2 * (((n-m:ℕ):ℝ)+1) :=
  memory_faithful_inverse_square twoPair_spec.1 twoPair_spec.2.1 twoPair_noncommuting

end QuantumCommon
