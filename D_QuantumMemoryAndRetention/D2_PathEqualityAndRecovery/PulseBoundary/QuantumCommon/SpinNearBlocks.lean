import QuantumCommon.SpinTransfer
import QuantumCommon.SpinSeat

/-! Trace distance and positive remainders on the individual blocks. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

theorem spin_near_blocks {m : ℕ}
    (D E : ∀ t : Fin (m/2+1), Matrix (Fin (m-2*t.val+1)) (Fin (m-2*t.val+1)) ℂ)
    {ε : ℝ} (hd : (blockDiagonal' D - blockDiagonal' E).IsHermitian)
    (ht : (blockDiagonal' D).trace.re = (blockDiagonal' E).trace.re) :
    spinNear (blockDiagonal' D) (blockDiagonal' E) ε ↔
      ∃ F : ∀ t : Fin (m/2+1), Matrix (Fin (m-2*t.val+1)) (Fin (m-2*t.val+1)) ℂ,
        (∀ t, (F t).PosSemidef) ∧ (∑ t, (F t).trace.re) ≤ ε ∧ ∀ t, D t ≤ E t + F t := by
  constructor
  · rintro ⟨_,_,he⟩
    obtain ⟨R,hr,hs,hu⟩ := spin_error_part _ _ hd ht he
    refine ⟨fun t => (spinSeat m t)ᴴ * R * spinSeat m t,
      fun t => hr.conjTranspose_mul_mul_same _, (spin_seat_trace R).trans_le hs, ?_⟩
    intro t
    have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).conjTranspose_mul_mul_same
      (spinSeat m t)
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul, spin_seat_action, spin_seat_action,
      Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, spin_seat_unit, Matrix.one_mul,
      ← Matrix.mul_assoc _ _ (D t), spin_seat_unit, Matrix.one_mul, ← Matrix.mul_assoc] at h
    exact sub_nonneg.mp h.nonneg
  · rintro ⟨F,hp,hs,hu⟩
    refine ⟨ht, hd, spin_half_of_part _ _ hd ht ⟨blockDiagonal' F, ?_, ?_, ?_⟩⟩
    · rw [← spin_seat_blocks m F]
      apply Matrix.posSemidef_sum
      exact fun t _ => (hp t).mul_mul_conjTranspose_same _
    · rwa [trace_blockDiagonal', Complex.re_sum]
    · rw [← blockDiagonal'_add, ← sub_nonneg, ← blockDiagonal'_sub, ← spin_seat_blocks m]
      apply Finset.sum_nonneg
      intro t _
      have h := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hu t))
      exact (h.mul_mul_conjTranspose_same _).nonneg

end QuantumCommon
