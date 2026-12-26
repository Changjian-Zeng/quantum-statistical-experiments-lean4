import OrdinaryLaw
import StackTwo

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

theorem stack_finite {J L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    (h : Ordinary c g) (X : Packet L) (Y : J → Packet L) (U : ∀ j, Matrix (Y j).D X.D ℂ)
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ (Y j).val i) (s : Finset J) (hs : s.Nonempty) :
    ∃ (P : Packet L) (V : Matrix P.D X.D ℂ),
      Vᴴ*V = (∑ j ∈ s, (U j)ᴴ*U j) ∧ g P = (∑ j ∈ s, g (Y j)) ∧
      ∀ i, V * X.val i * Vᴴ ≤ (s.card:ℝ) • P.val i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.card_insert_of_notMem hj]
    rcases s.eq_empty_or_nonempty with rfl|ne
    · refine ⟨Y j,U j,by simp,by simp,fun i => ?_⟩
      simpa using le j i
    obtain ⟨P,V,gram,val,bound⟩ := ih ne
    refine ⟨(Y j).sum P,fromRows (U j) V,?_,?_,?_⟩
    · change (fromRows (U j) V)ᴴ * fromRows (U j) V = _
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,gram]
    · rw [h.add,val]
    · intro i
      rw [Nat.cast_add,Nat.cast_one,add_comm]
      have pos : (0:ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
      exact stack_two (X.hp i).posSemidef pos (le j i) (bound i)

end CongruentForms
#print axioms CongruentForms.stack_finite
