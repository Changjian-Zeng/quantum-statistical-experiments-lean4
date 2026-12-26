import SymmetricMatrix
import SymmetricList

noncomputable section
namespace ExteriorPowers
open PeakForms TraceStates JointGrid SingleSign CongruentForms Matrix QCert

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem matrix_symmetric_power (m : Compatible M) (X : Packet L) (n k : ℕ) :
    (M (symPacket X n) ^ (k + 1)).trace =
      (diagonal (fun t => (symList (m.pos X).1.eigenvalues n t : ℂ)) ^ (k + 1)).trace := by
  obtain ⟨U, i, _, u⟩ := symmetric_unitary (m.pos X).1 n
  rw [sym_diagonal] at u
  rw [compatible_symmetric m, u]
  exact iso_trace_power i _ k

theorem matrix_symmetric_top (m : Compatible M) (X : Packet L) [Nonempty X.D] (n : ℕ) :
    topValue M 1 (symPacket X n) = (topValue M 1 X) ^ n := by
  have nt : Nonempty ↥(typeSet X.D n) := (type_nonempty X.D n).to_subtype
  have : Nonempty (symPacket X n).D := nt
  rw [top_eigen X (m.pos X), Real.rpow_one, ← symList_peak (m.pos X).eigenvalues_pos n]
  exact top_from_powers (symPacket X n) (m.pos _) (symList (m.pos X).1.eigenvalues n)
    (symList_pos (m.pos X).eigenvalues_pos n) (matrix_symmetric_power m X n)

end ExteriorPowers

#print axioms ExteriorPowers.matrix_symmetric_power
#print axioms ExteriorPowers.matrix_symmetric_top
