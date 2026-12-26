import QuantumCommon.SpinReduce
import QuantumCommon.SpinPairDecision

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


def spinCap (n m : ℕ) := 2*(n+1)^2*(m+1)^2+1

variable {n m k : ℕ} {I : Type}

theorem spin_cap_dims (b : Fin (n/2+1)) (t : Fin (m/2+1)) :
    2*(Fintype.card (Fin (n-2*b.val+1)))^2 *
      (Fintype.card (Fin (m-2*t.val+1)))^2 < spinCap n m := by
  rw [Fintype.card_fin,Fintype.card_fin,spinCap]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _))

def spinBounded (k : ℕ) (D : I → SpinBlocks n) (E : I → SpinBlocks m) (ε : I → ℝ) : Prop :=
  ∃ L : SpinPieces n m (spinCap n m),
    (∀ b t j, (L b t j).rank ≤ k) ∧
    (∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) ∧
    ∀ i, spinCover (spinProcess L (D i)) (E i) (ε i)

theorem spin_cap {D : I → SpinBlocks n} {E : I → SpinBlocks m} {ε : I → ℝ} :
    spinLocal k D E ε ↔ spinBounded k D E ε := by
  constructor
  · rintro ⟨r,L,hr,hf,he⟩
    choose M hm hg ha using fun b t =>
      spin_reduce (L b t) (hr b t) (spin_cap_dims b t)
    refine ⟨M,hm,fun b => ?_,fun i => ?_⟩
    · simp_rw [hg]
      exact hf b
    · have h : spinProcess M (D i) = spinProcess L (D i) := by
        funext t
        exact Finset.sum_congr rfl fun b _ => ha b t (D i b)
      rw [h]
      exact he i
  · rintro ⟨M,hm,hf,he⟩
    exact ⟨_,M,hm,hf,he⟩

end QuantumCommon
