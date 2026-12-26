import QuantumCommon.Joint

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Pure computational basis states on one qubit. -/
noncomputable def bit (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := single i i 1

theorem bit_state (i : Fin 2) : IsQuantumState (bit i) := by
  constructor
  · simpa [bit] using Matrix.posSemidef_conjTranspose_mul_self (single i i (1 : ℂ))
  · simp [bit]

/-- With one channel per label, the identity and the swap suffice. With a
    common channel even unrestricted interpolation of these states fails. -/
theorem rowwise_not_joint :
    (∀ i, IsQuantumState (bit 0) ∧ IsQuantumState (bit i)) ∧
    (∀ i, ∃ Φ : CPTPMap (Fin 2) (Fin 2), Φ.apply (bit 0) = bit i) ∧
    ¬ Exact (fun _ => bit 0) bit ∧ ¬ StateGram 2 (fun _ => bit 0) bit := by
  have hn : ¬ Exact (fun _ => bit 0) bit := by
    rintro ⟨Φ, h⟩
    have he : bit 0 = bit 1 := (h 0).symm.trans (h 1)
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
    simp [bit] at hc
  refine ⟨fun i => ⟨bit_state 0, bit_state i⟩, ?_, hn, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨CPTPMap.id (Fin 2), CPTPMap.id_apply _⟩
    · let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
      have hS : Sᴴ * S = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨{ krausLen := 1, kraus := fun _ => S, trace_preserving := by simpa using hS }, ?_⟩
      change (∑ _ : Fin 1, S * bit 0 * Sᴴ) = bit 1
      rw [Fintype.sum_unique]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, bit, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · intro h
    apply hn
    apply (exact_state_iff _ _ fun _ => (bit_state 0).1).mpr
    simpa using h

/-- Trace preservation on a nonzero input space excludes Kraus rank bound zero,
    even for an empty family of requested outputs. -/
theorem no_rank_zero {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    ¬ RankExact 0 X Y := by
  rintro ⟨Φ, hb, _⟩
  have hz (t) : Φ.kraus t = 0 := by
    have h := Nat.eq_zero_of_le_zero (hb t)
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact h
  have ht := Φ.trace_preserving
  simp [hz] at ht

/-- For a zero preparation the Gram test alone admits the empty Kraus list.
    This example uses zero matrices, not normalized quantum states. -/
theorem zero_preparation_gap :
    GramFamily 0 (0 : Matrix Unit Unit ℂ) (fun _ : Unit => 1)
      (fun _ => (0 : Matrix Unit Unit ℂ)) ∧
    ¬ RankExact 0 (fun _ : Unit => (0 : Matrix Unit Unit ℂ))
      (fun _ => (0 : Matrix Unit Unit ℂ)) := by
  refine ⟨⟨0, fun _ => 0, fun t => Fin.elim0 t, by simp, fun _ => by simp⟩, no_rank_zero _ _⟩

end QuantumCommon
