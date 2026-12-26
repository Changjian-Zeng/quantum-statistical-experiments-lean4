import QuantumCommon.IndexOrderBitFlip

/-! A parity experiment on a chosen set of labels, extended by a uniform
state on every other label. The uniform state is invariant under permutations. -/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder Classical
set_option maxHeartbeats 500000

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] {T : Set τ} {t : ℝ}

def indexBadUniform (σ : Type) [Fintype σ] [DecidableEq σ] := indexBitX (σ := σ) 0 none

def indexBadX (e : Option σ ≃ T) (t : ℝ) (i : τ) :=
  if h : i ∈ T then indexBitX t (e.symm ⟨i,h⟩) else indexBadUniform σ

def indexBadY (e : Option σ ≃ T) (t : ℝ) (i : τ) :=
  if h : i ∈ T then indexBitY t (e.symm ⟨i,h⟩) else indexBadUniform σ

theorem indexBadX_on (e : Option σ ≃ T) (t : ℝ) (k : Option σ) :
    indexBadX e t (e k).val = indexBitX t k := by
  simp [indexBadX,(e k).property]

theorem indexBadY_on (e : Option σ ≃ T) (t : ℝ) (k : Option σ) :
    indexBadY e t (e k).val = indexBitY t k := by
  simp [indexBadY,(e k).property]

theorem indexBadUniform_pos (σ : Type) [Fintype σ] [DecidableEq σ] :
    (indexBadUniform σ).PosDef := by
  have h (x : σ → Bool) : 0 < indexBitP 0 none x := by
    simp only [indexBitP,zero_mul,add_zero]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact PosDef.diagonal fun x => Complex.real_lt_real.mpr (h x)

theorem indexBadUniform_perm (p : Equiv.Perm (σ → Bool)) :
    (indexBadUniform σ).submatrix p p = indexBadUniform σ := by
  rw [indexBadUniform,indexBitX,diagLaw,submatrix_diagonal_equiv]
  apply congrArg diagonal
  funext x
  simp [indexBitP]

theorem indexBadX_pos (e : Option σ ≃ T) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : τ) :
    (indexBadX e t i).PosDef := by
  unfold indexBadX
  split
  · exact indexBitX_pos ht _
  · exact indexBadUniform_pos _

theorem indexBadY_pos (e : Option σ ≃ T) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : τ) :
    (indexBadY e t i).PosDef := by
  unfold indexBadY
  split
  · exact indexBitY_pos ht _
  · exact indexBadUniform_pos _

variable [Nonempty σ]

theorem indexBadUniform_state (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] :
    IsQuantumState (indexBadUniform σ) := by
  refine ⟨(indexBadUniform_pos σ).posSemidef,?_⟩
  rw [indexBadUniform,indexBitX,diagLaw,trace_diagonal,← Complex.ofReal_sum,indexBitP_sum,
    Complex.ofReal_one]

theorem indexBadX_state (e : Option σ ≃ T) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : τ) :
    IsQuantumState (indexBadX e t i) := by
  unfold indexBadX
  split
  · exact indexBitX_state ht _
  · exact indexBadUniform_state _

theorem indexBadY_state (e : Option σ ≃ T) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : τ) :
    IsQuantumState (indexBadY e t i) := by
  unfold indexBadY
  split
  · exact indexBitY_state ht _
  · exact indexBadUniform_state _

end QuantumCommon
