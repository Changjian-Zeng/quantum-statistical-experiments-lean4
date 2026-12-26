import OrbitTransfer
import OrbitPrivate

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

theorem admissible_pair {b : ℕ} {A : Fin 2 → Space b} :
    Admissible A ↔ (∀ i, IsQuantumState (A i)) ∧ A 0 * A 1 ≠ 0 := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    rcases h with ⟨v,hv,hx⟩|⟨_,h⟩
    · obtain ⟨x,h0⟩ := hx 0
      obtain ⟨y,h1⟩ := hx 1
      rw [mulVecLin_apply] at h0 h1
      intro e
      have hz : A 0 *ᵥ v = 0 := by rw [← h1,mulVec_mulVec,e,zero_mulVec]
      have h' : star (A 0 *ᵥ x) ⬝ᵥ v = 0 := by
        rw [Matrix.star_mulVec,(ha 0).1.isHermitian.eq,← dotProduct_mulVec,hz,dotProduct_zero]
      rw [h0] at h'
      exact hv ((star_dotProduct_self_eq_zero_iff _).mp h')
    exact h 0 1 (by decide)
  rintro ⟨ha,h⟩
  refine ⟨ha,.inr ⟨rfl,?_⟩⟩
  intro i j hij
  have e : A 1 * A 0 ≠ 0 := by
    intro f
    apply h
    simpa only [conjTranspose_mul,(ha 0).1.isHermitian.eq,(ha 1).1.isHermitian.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose f
  fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact e

variable {X : Fin 2 → Space 2}

theorem flags_minimum (hx : ∀ i, IsFaithfulState (X i)) (hne : X 0 * X 1 ≠ X 1 * X 0)
    (l : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (aux : Bool) (n m : ℕ), m ≤ n → n-m ≤ l →
      Feasible aux (gapFlags X) n m (cost aux (gapFlags X) n m) ∧
      c * n ≤ cost aux (gapFlags X) n m ∧ cost aux (gapFlags X) n m ≤ m+1 := by
  have hp := fun i => (hx i).1
  obtain ⟨c,hc,lower⟩ := fixed_loss (gap_flags_state hp (fun i => (hx i).2))
    (gap_flags_short hp) (gap_half_noncommuting hne) l
  refine ⟨c,hc,?_⟩
  intro aux n m le hl
  have upper : Feasible aux (gapFlags X) n m (m+1) :=
    ⟨Nat.succ_pos _,.inl (flags_upper X hx le)⟩
  have best : Feasible aux (gapFlags X) n m (cost aux (gapFlags X) n m) :=
    Nat.sInf_mem (s := {k | Feasible aux (gapFlags X) n m k}) ⟨_,upper⟩
  refine ⟨best,(lower n m _ hl ?_).2,cost_le upper⟩
  rcases best.2 with a|⟨_,b,D,hD,u⟩
  · exact .inl a
  exact .inr ⟨b,D,hD.1,(admissible_pair.mp hD).2,u⟩

end OrbitFlags

#print axioms OrbitFlags.admissible_pair
#print axioms OrbitFlags.flags_minimum
