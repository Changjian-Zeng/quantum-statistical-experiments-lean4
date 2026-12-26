import Main
import QuantumCommon.Sufficient

namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

theorem floor_positive_of_injective_faithful
    {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype τ] [Nonempty ο] {X : τ → Sq ι} {Y : τ → Sq ο}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hi : Function.Injective X) :
    ∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks X Y) r := by
  apply (floor_positive_iff_tests hx (fun i => (hy i).isQuantumState)).mpr
  have full (i : τ) : LinearMap.range (Y i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hy i).1.isUnit)
  refine ⟨fun i j h => congrArg Y (hi h),fun i j _ => ?_,?_⟩
  · rw [full j]
    exact le_top
  · intro S T h
    obtain ⟨v,w,_,_,hv⟩ := h
    obtain ⟨i⟩ := ‹Nonempty ο›
    refine ⟨Pi.single i 1, Pi.single i 1,fun j _ => ?_,fun j _ => ?_,?_⟩
    · rw [full]
      exact Submodule.mem_top
    · rw [full]
      exact Submodule.mem_top
    · simp [dotProduct, Pi.single_apply]

theorem concrete_floor :
    ∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks ![leftR,leftS] ![rightR,rightS]) r := by
  apply floor_positive_of_injective_faithful
  · intro i
    fin_cases i
    · exact ⟨leftR_valid.1.posSemidef,leftR_valid.2⟩
    · exact ⟨leftS_valid.1.posSemidef,leftS_valid.2⟩
  · intro i
    fin_cases i
    · exact rightR_valid
    · exact rightS_valid
  · have hne : leftR ≠ leftS := by
      intro h
      apply left_ne
      rw [h]
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl

end QuantumCommon
