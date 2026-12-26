import QuantumCommon.ChoiSDP

/-! A channel on diagonal inputs is equivalent to a list of output
states, one for each letter. No diagonal restriction is placed on them. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def letterState (i : I) : Sq I := diagonal (fun k => if i = k then (1:ℂ) else 0)

theorem letter_state (i : I) : IsQuantumState (letterState i) := by
  constructor
  · rw [letterState, posSemidef_diagonal_iff]
    intro j
    split
    · exact zero_le_one
    · exact le_rfl
  · simp [letterState,trace_diagonal]

theorem diagonal_exact_iff (x : τ → I → ℂ) (Y : τ → Sq J) :
    Exact (fun t => diagonal (x t)) Y ↔
      ∃ R : I → Sq J, (∀ i, IsQuantumState (R i)) ∧
        ∀ t, ∑ i, x t i • R i = Y t := by
  constructor
  · rintro ⟨Φ,hΦ⟩
    refine ⟨fun i => Φ.toLinearMap (letterState i),?_,?_⟩
    · exact fun i => ⟨Φ.apply_posSemidef (letter_state i).1,
        (Φ.apply_trace _).trans (letter_state i).2⟩
    intro t
    have he : ∑ i, x t i • letterState i = diagonal (x t) := by
      ext a b
      by_cases h : a = b
      · subst b
        simp [Matrix.sum_apply,letterState]
      · simp [Matrix.sum_apply,letterState,h]
    simp only [← map_smul, ← map_sum,he]
    exact hΦ t
  · rintro ⟨R,hR,hY⟩
    let G := ∑ a : I, letterState a ⊗ₖ R a
    have hg (a b : I) (i j : J) : G (a,i) (b,j) = if a = b then R a i j else 0 := by
      by_cases h : a = b
      · subst b
        simp [G,Matrix.sum_apply,letterState,ite_mul]
      · simp [G,Matrix.sum_apply,letterState,h]
    apply (exact_iff_choi_sdp _ _).mpr
    refine ⟨G, Matrix.posSemidef_sum _ (fun a _ =>
      (letter_state a).1.kronecker (hR a).1), ?_, ?_⟩
    · intro a b
      by_cases h : a = b
      · subst b
        simp only [hg,ite_true]
        exact (hR a).2
      · simp [hg,h]
    · intro t i j
      rw [← hY t]
      simp [hg, Matrix.sum_apply, Matrix.diagonal_apply, mul_ite]

end QuantumCommon