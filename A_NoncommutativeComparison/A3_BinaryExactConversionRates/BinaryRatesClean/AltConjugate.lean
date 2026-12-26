import WedgeTrace
import WordLift
import DiagonalPower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L : Type}

theorem word_alt (X Y : Packet L) (T : Matrix X.D Y.D ℂ)
    (α : Type) [Fintype α] [DecidableEq α] :
    let V : Matrix (words X α).D (words Y α).D ℂ := wpow α T
    altMean (slotRep X α) * V = V * altMean (slotRep Y α) := by
  intro V
  rw [altMean, altMean, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun A : Matrix (words X α).D (words Y α).D ℂ => parity π • A)
    (word_slot X Y T π)

theorem iso_trace_power {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    {U : Matrix D E ℂ} (i : Uᴴ * U = 1) (A : Sq E) (n : ℕ) :
    ((U * A * Uᴴ) ^ (n + 1)).trace = (A ^ (n + 1)).trace := by
  have p : (U * A * Uᴴ) ^ (n + 1) = U * A ^ (n + 1) * Uᴴ := by
    induction n with
    | zero => rw [pow_one, pow_one]
    | succ n ih =>
      rw [pow_succ _ (n + 1), ih, pow_succ _ (n + 1), ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, i, Matrix.mul_one, Matrix.mul_assoc U]
  rw [p, Matrix.trace_mul_cycle, i, Matrix.one_mul]

theorem alt_conjugate (X : Packet L) {H : Sq X.D} (h : H.IsHermitian) (k n : ℕ) :
    ((altMean (slotRep X (Fin k)) *
      (show Sq (words X (Fin k)).D from wpow (Fin k) H)) ^ (n + 1)).trace =
      ∑ s : WedgeIndex X.D k, (wedgeList h.eigenvalues k s : ℂ)^(n+1) := by
  let U : Sq X.D := h.eigenvectorUnitary
  let p := fun i => (h.eigenvalues i : ℂ)
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have e : H = U * diagonal p * Uᴴ := h.spectral_theorem
  let V : Sq (words X (Fin k)).D := wpow (Fin k) U
  let A : Sq (words X (Fin k)).D := wpow (Fin k) H
  let P := altMean (slotRep X (Fin k))
  have i : Vᴴ * V = 1 := word_iso u (Fin k)
  have c : P * V = V * P := word_alt X X U (Fin k)
  have a : A = V * diagPower X p (Fin k) * Vᴴ := by
    change wpow (Fin k) H = wpow (Fin k) U *
      diagonal (fun x : Fin k → X.D => ∏ j, p (x j)) * (wpow (Fin k) U)ᴴ
    rw [e, wpow_mul, wpow_mul, ← wpow_star, diagonal_word]
  change ((P * A) ^ (n + 1)).trace = _
  rw [a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c, Matrix.mul_assoc V P, iso_trace_power i]
  exact wedge_power X h.eigenvalues k n

end ExteriorPowers

#print axioms ExteriorPowers.word_alt
#print axioms ExteriorPowers.iso_trace_power
#print axioms ExteriorPowers.alt_conjugate
