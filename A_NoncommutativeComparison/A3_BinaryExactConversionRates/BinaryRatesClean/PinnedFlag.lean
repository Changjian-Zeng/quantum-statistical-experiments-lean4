import PinnedCompare
import PinnedScalar

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {a b : ℝ}

theorem pinned_split (ha : 0 < a) (hb : 0 < b) :
    ∃ (Φ : CPTPMap D (D ⊕ D)) (Ψ : CPTPMap (D ⊕ D) D),
      (∀ A : Sq D, Φ.apply ((a+b) • A) = fromBlocks (a • A) 0 0 (b • A) ∧
        Ψ.apply (fromBlocks (a • A) 0 0 (b • A)) = (a+b) • A) ∧
      ∀ (s : ℝ), s < 1 → ∀ X : Sq D,
        Full Φ (weight (a+b) s X) (fromBlocks (weight a s X) 0 0 (weight b s X)) s 0 ∧
        Full Ψ (fromBlocks (weight a s X) 0 0 (weight b s X)) (weight (a+b) s X) s 0 := by
  have h := add_pos ha hb
  have p := div_pos ha h
  have q := div_pos hb h
  have eq : a/(a+b) + b/(a+b) = 1 := by rw [← add_div, div_self h.ne']
  refine ⟨forkChannel D p.le q.le eq, foldChannel D, ?_, ?_⟩
  · intro A
    constructor
    · rw [fork_apply, smul_smul, smul_smul, div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne']
    · rw [fold_apply, add_smul]
      rfl
  · intro s hu X
    obtain ⟨l, r⟩ := normalized_scales ha hb s X
    rw [← l, ← r]
    exact ⟨full_fork p q eq hu _, full_fold p q eq hu _⟩

theorem scalar_pos_add {L : Type} {w : L → ℝ} (hw : OpenPowers w)
    (ha : 0 < a) (hb : 0 < b) :
    PairEq w ((scalarPos w ha).sum (scalarPos w hb)) (scalarPos w (add_pos ha hb)) := by
  obtain ⟨Φ, Ψ, h, k⟩ := pinned_split (D := Unit) ha hb
  have eq (c : ℝ) (hc : 0 < c) (i : L) : weight c (w i) (1:Sq Unit) = unitFactor w c i := by
    rw [unitFactor, weight, rpow_def_of_pos hc, show log c * (-w i/2) = -w i * log c / 2 by ring]
  have weak (i : L) := k (w i) (hw i).2.1 (1 : Sq Unit)
  refine ⟨⟨Ψ, (h 1).2, ?_⟩, ⟨Φ, (h 1).1, ?_⟩⟩
  · intro i
    have p := (weak i).2
    rw [eq a ha, eq b hb, eq (a+b) (add_pos ha hb)] at p
    exact p
  · intro i
    have p := (weak i).1
    rw [eq a ha, eq b hb, eq (a+b) (add_pos ha hb)] at p
    exact p

end PinnedRates

#print axioms PinnedRates.pinned_split
#print axioms PinnedRates.scalar_pos_add

