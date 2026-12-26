import WordLift
import DiagonalPower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid SingleSign QCert Matrix

variable {L : Type}

theorem cycle_power (X : Packet L) {H : Sq X.D} (h : H.IsHermitian) (n : ℕ) :
    (wpow (Option (Fin n)) H *
      (show Sq (Option (Fin n) → X.D) from
        slotRep X (Option (Fin n)) (pathSwap (List.finRange n)))).trace =
      (H ^ (n + 1)).trace := by
  let U : Sq X.D := h.eigenvectorUnitary
  let p := fun i => (h.eigenvalues i : ℂ)
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have v : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have e : H = U * diagonal p * Uᴴ := h.spectral_theorem
  have ep (k : ℕ) : H ^ k = U * diagonal p ^ k * Uᴴ := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, v]
    | succ k ih =>
      rw [pow_succ, ih, e, pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Uᴴ U, u, Matrix.mul_one, Matrix.mul_assoc U]
  let π := pathSwap (List.finRange n)
  let S : Sq (Option (Fin n) → X.D) := slotRep X _ π
  let V := wpow (Option (Fin n)) U
  let A := wpow (Option (Fin n)) (diagonal p)
  have i : Vᴴ * V = 1 := word_iso u _
  have c : S * V = V * S := word_slot X X U π
  have z : wpow (Option (Fin n)) H = V * A * Vᴴ := by
    rw [e, wpow_mul, wpow_mul, ← wpow_star]
  change (wpow (Option (Fin n)) H * S).trace = _
  rw [z, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c,
    Matrix.mul_assoc V S, Matrix.trace_mul_cycle V, i, Matrix.one_mul,
    Matrix.trace_mul_comm S, ep, Matrix.trace_mul_cycle U, u, Matrix.one_mul,
    diagonal_pow, trace_diagonal]
  unfold A
  rw [diagonal_word]
  exact (diag_fixed X p π).trans (fixed_powers p n)

end ExteriorPowers

#print axioms ExteriorPowers.cycle_power
