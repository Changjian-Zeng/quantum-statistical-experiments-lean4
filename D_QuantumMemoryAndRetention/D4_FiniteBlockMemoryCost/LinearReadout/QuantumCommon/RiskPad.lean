import QuantumCommon.SpanPad
import QuantumCommon.ReadoutBinary

/-! An isometric input extension preserves every finite measurement law. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

variable {F G : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

theorem risk_pad_measure {V : Matrix G F ℂ} (hv : Vᴴ * V = 1)
    (I : Type) [Fintype I] [Nonempty I] (M : I → Matrix F F ℂ)
    (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1) :
    ∃ N : I → Matrix G G ℂ, (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
      ∀ (P : Matrix F F ℂ) i, testRow N (V * P * Vᴴ) i = testRow M P i := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  let S := 1 - V * Vᴴ
  have hz : S * V = 0 := by
    rw [show S = 1 - V * Vᴴ from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hv, Matrix.mul_one, sub_self]
  have he : Sᴴ * S = S := by
    rw [show Sᴴ = S by simp [S]]
    calc
      _ = S * (1 - V * Vᴴ) := rfl
      _ = S := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hz,
        Matrix.zero_mul, sub_zero]
  have hp : S.PosSemidef := he ▸ Matrix.posSemidef_conjTranspose_mul_self S
  let N := fun i => V * M i * Vᴴ + if i = a then S else 0
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i
    apply ((hm i).mul_mul_conjTranspose_same V).add
    split
    · exact hp
    · exact Matrix.PosSemidef.zero
  · unfold N
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one]
    simp [S]
  · intro P i
    have h : N i * V = V * M i := by
      unfold N
      rw [Matrix.add_mul, Matrix.mul_assoc (V * M i), hv, Matrix.mul_one]
      split <;> simp [hz]
    unfold testRow
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hv, Matrix.one_mul]

theorem risk_pad {d : ℕ} (hd : 2 ≤ d) :
    ∃ V : Matrix (Fin d) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] (M : I → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i, (M i).PosSemidef) → (∑ i, M i = 1) →
        ∃ N : I → Matrix (Fin d) (Fin d) ℂ, (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
          ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) i, testRow N (V * P * Vᴴ) i = testRow M P i :=
  ⟨padMatrix (Fin.castLEEmb hd), pad_isometry _, risk_pad_measure (pad_isometry _)⟩

omit [DecidableEq G] in
theorem risk_pad_gram {T H : Type} [Fintype T] [DecidableEq H] {V : Matrix G F ℂ}
    (hv : Vᴴ * V = 1) (A : T → Matrix F H ℂ) (ha : ∑ t, (A t)ᴴ * A t = 1) :
    ∑ t, (V * A t)ᴴ * (V * A t) = 1 := by
  refine Eq.trans ?_ ha
  exact Finset.sum_congr rfl fun t _ => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]

end QuantumCommon

