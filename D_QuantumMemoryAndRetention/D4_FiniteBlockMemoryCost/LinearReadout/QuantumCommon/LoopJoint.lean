import QuantumCommon.LoopLower
import QuantumCommon.LoopWords
import QuantumCommon.LoopFlat
import QuantumCommon.BellUpper
import QuantumCommon.FourLinks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

theorem loop_joint_upper :
    ViaMemory 4 (fun i => loopX i ⊗ₖ loopX i) (fun i => loopX i ⊗ₖ loopX i) :=
  orthogonal_families_upper _ (fun i => (loopX_psd i).kronecker (loopX_psd i))
    loopBell (72:ℂ)⁻¹ loop_bell_orthogonal loop_bell_sum

theorem loop_joint_iff (k : ℕ) :
    ViaMemory k (fun i => loopX i ⊗ₖ loopX i) (fun i => loopX i ⊗ₖ loopX i) ↔ 4 ≤ k :=
  ⟨linked_lower (fun i => (loopX_psd i).kronecker (loopX_psd i))
    loop_flat_nonzero loop_flat_apply,fun h => memory_mono h loop_joint_upper⟩

/-- An exact joint return can cost strictly less quantum memory
than returning either input alone, even with no vanishing word. -/
theorem loop_strict :
    QuantumCat.IsPairwiseNonOrthogonal loopX ∧
    (∀ l : List (Fin 4), (l.map loopX).prod ≠ 0) ∧
    (∀ k, ViaMemory k loopX loopX ↔ 8 ≤ k) ∧
    (∀ k, ViaMemory k (fun i => loopX i ⊗ₖ loopX i) (fun i => loopX i ⊗ₖ loopX i) ↔
      4 ≤ k) :=
  ⟨loopX_nonorthogonal,loopX_all_words,loop_memory_iff,loop_joint_iff⟩

end QuantumCommon
