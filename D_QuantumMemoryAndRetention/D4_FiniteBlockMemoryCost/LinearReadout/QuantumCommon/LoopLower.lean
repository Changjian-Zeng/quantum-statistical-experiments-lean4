import QuantumCommon.LoopLowerCore
import QuantumCommon.LoopGram
import QuantumCommon.LoopStack
import QuantumCommon.OrbitFreqPure

/-! Exact memory threshold of the four loop rows on the original register. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem loop_lower {k : ℕ} (h : ViaMemory k loopX loopX) : 8 ≤ k :=
  loop_lower_of loop_gram loop_stack_injective h

/-- One channel preserving the eight individual columns also preserves
each of their four normalized two-column mixtures. -/
theorem loop_upper : ViaMemory 8 loopX loopX := by
  let x := fun z : Fin 4 × Fin 2 => fun t => loopV z.1 t z.2
  have he (i : Fin 4) : loopX i = (6 : ℂ)⁻¹ • ∑ j : Fin 2, vecProj (x (i, j)) := by
    ext t s
    simp only [loopX, Matrix.mul_apply, Matrix.smul_apply, conjTranspose_apply,
      Matrix.sum_apply, vecProj_apply, x]
  obtain ⟨Φ, hr, hp⟩ := pure_family_rank x
  apply (memory_rank_iff _ _ _).mpr
  refine ⟨Φ, by simpa using hr, fun i => ?_⟩
  change Φ.toLinearMap (loopX i) = loopX i
  rw [he, map_smul, map_sum]
  exact congrArg (fun M => (6 : ℂ)⁻¹ • M)
    (Finset.sum_congr rfl (fun j _ => hp (i, j)))

theorem loop_memory_iff (k : ℕ) : ViaMemory k loopX loopX ↔ 8 ≤ k :=
  ⟨loop_lower, fun h => memory_mono h loop_upper⟩

end QuantumCommon
