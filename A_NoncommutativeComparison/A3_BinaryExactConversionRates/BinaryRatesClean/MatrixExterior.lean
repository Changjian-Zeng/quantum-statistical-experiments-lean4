import AltConjugate
import CompatibleProduct
import TopPair

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms QCert Matrix

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_words (m : Compatible M) (X : Packet L) (k : ℕ) :
    M (words X (Fin k)) = wpow (Fin k) (M X) :=
  m.tensor X k

theorem matrix_exterior_power (m : Compatible M) {X : Packet L} {A : ℕ → Packet L}
    (a : Exterior X A) (k n : ℕ) :
    ((M (A k)) ^ (n+1)).trace =
      ∑ s : WedgeIndex X.D k, (wedgeList (m.pos X).1.eigenvalues k s : ℂ)^(n+1) := by
  obtain ⟨U, i, p, t⟩ := a k
  have c := congrArg Matrix.conjTranspose (compatible_frame m t i)
  rw [conjTranspose_mul, conjTranspose_mul, (m.pos _).1.eq, (m.pos _).1.eq] at c
  have h : U * M (A k) * Uᴴ = altMean (slotRep X (Fin k)) * M (words X (Fin k)) := by
    rw [Matrix.mul_assoc, c, ← Matrix.mul_assoc, p]
  rw [← iso_trace_power i, h, compatible_words m X k]
  exact alt_conjugate X (m.pos X).1 k n

end ExteriorPowers

#print axioms ExteriorPowers.compatible_words
#print axioms ExteriorPowers.matrix_exterior_power
