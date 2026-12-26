import QuantumCommon.JdBlocks
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- Choice between the two outcomes is external to this certificate. -/
inductive JdTree (P M : ℕ) : ℕ → ℕ → ℕ → Prop where
  | empty {n i : ℕ} : JdTree P M n i 0
  | exchange {n u : ℕ} : P ≤ n → JdTree P M (n-P) 0 (u-P) → JdTree P M n M u
  | read {n i u : ℕ} : i < M → JdTree P M n i u → JdTree P M n (i+1) (u+1) →
      JdTree P M (n+1) i (u+1)

theorem jdCount (hp : 0 < P) (hi : i ≤ M) (hu : u ≤ h*P)
    (hn : u+P-1+h*M ≤ n+i) : JdTree P M n i u := by
  induction n using Nat.strong_induction_on generalizing i u h with
  | ind n ih =>
    cases u with
    | zero => exact .empty
    | succ u =>
      cases h with
      | zero => simp at hu
      | succ h =>
        rw [Nat.succ_mul] at hn hu
        have hz : P ≤ n := by omega
        rcases hi.eq_or_lt with e|e
        · subst i
          apply JdTree.exchange hz
          by_cases hsmall : u+1 ≤ P
          · rw [Nat.sub_eq_zero_of_le hsmall]
            exact .empty
          · apply ih (n-P) (by omega) (h := h) (Nat.zero_le _)
            · omega
            · omega
        · cases n with
          | zero => omega
          | succ n =>
            apply JdTree.read e
            · apply ih n (by omega) (h := h+1) hi
              · rw [Nat.succ_mul]; omega
              · rw [Nat.succ_mul]; omega
            · apply ih n (by omega) (h := h+1) e
              · rw [Nat.succ_mul]; omega
              · rw [Nat.succ_mul]; omega

theorem jdCount_full (hp : 0 < P) (hm : 0 < M) (hn : P ≤ n)
    (hu : u ≤ P ∨ (u-P ≤ h*P ∧ (u-P)+P-1+h*M ≤ n-P)) :
    JdTree P M n M u := by
  apply JdTree.exchange hn
  rcases hu with hl|⟨hl,hg⟩
  · rw [Nat.sub_eq_zero_of_le hl]
    exact .empty
  · exact jdCount hp hm.le hl (by omega)

theorem jdCount_edge :
    JdTree 2 1 2 1 2 ∧ ¬ ∃ h : ℕ, 2 ≤ h*2 ∧ 2+2-1+h*1 ≤ 2+1 := by
  exact ⟨.exchange le_rfl .empty,by omega⟩

end QuantumCommon
