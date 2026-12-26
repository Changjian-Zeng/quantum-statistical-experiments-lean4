import QuantumCommon.PowerFrame
import QuantumCommon.LoopStack

namespace QuantumCommon
open Matrix BlockDiagMemory

private theorem loopStack_left : ∃ U : Matrix (Fin 4 × Fin 2) (Fin 12) ℂ,
    U * loopStack = 1 := by
  obtain ⟨g, hg⟩ := loopStack.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr loop_stack_injective)
  obtain ⟨U, hU⟩ := Matrix.toLin'.surjective g
  refine ⟨U, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, hU, Matrix.toLin'_one]
  exact hg

/-- The same block selector tensored at all positions annihilates the other
frames as soon as there is at least one position. -/
theorem powerFrame_left {n : ℕ} (hn : 0 < n) (i : Fin 4) :
    ∃ L : Matrix (Fin n → Fin 2) (Fin n → Fin 12) ℂ,
      ∀ j, L * powerFrame n j = if i = j then 1 else 0 := by
  obtain ⟨U, hU⟩ := loopStack_left
  let R : Matrix (Fin 2) (Fin 12) ℂ := Matrix.of fun a b => U (i,a) b
  have hr (j : Fin 4) : R * loopV j = if i = j then 1 else 0 := by
    ext x y
    have h := congrArg (fun A => A (i,x) (j,y)) hU
    change (R * loopV j) x y = (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) (i,x) (j,y) at h
    rw [h]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  refine ⟨framePower R n, fun j => ?_⟩
  rw [powerFrame, framePower_pair, hr]
  split
  · exact tensorPowerMat_one n
  · ext x y
    simp [tensorPowerMat_apply, hn.ne']

theorem powerFrame_independent {n : ℕ} (hn : 0 < n)
    (x : Fin 4 → ((Fin n → Fin 2) → ℂ)) (h : ∑ i, powerFrame n i *ᵥ x i = 0) :
    ∀ i, x i = 0 := by
  intro i
  obtain ⟨L, hL⟩ := powerFrame_left hn i
  have he := congrArg L.mulVecLin h
  rw [map_sum, map_zero] at he
  rw [Finset.sum_eq_single i] at he
  · simpa [Matrix.mulVec_mulVec, hL] using he
  · intro j _ hji
    simp [Matrix.mulVec_mulVec, hL, Ne.symm hji]
  · simp

end QuantumCommon
