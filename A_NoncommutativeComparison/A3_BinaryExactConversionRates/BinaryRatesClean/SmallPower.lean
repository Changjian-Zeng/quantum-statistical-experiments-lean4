import OrbitFamily
import SimpleFamilyFold
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

theorem small_power (X : Packet L) (hd : 0 < D) (n : ℕ) :
    ∃ P : Packet L, Fintype.card P.D ≤ (n+1)^(Fintype.card X.D ^ 2) ∧
      ∀ {f : Packet L → ℝ}, EvalLaw D f → f P = f X ^ n := by
  obtain ⟨S,m,a⟩ := simple_family (X.tensor n)
  obtain ⟨P,e,h⟩ := fold_family a hd
  exact ⟨P,e.trans_le (orbit_size a),fun {_} f => (h f).trans (f.tensor X n)⟩

theorem small_nonempty [Nonempty X.D] (h : EvalLaw D g) {P : Packet L} {n : ℕ}
    (e : g P = g X ^ n) : Nonempty P.D := by
  by_contra! ne
  exact (pow_pos (h.pos X ‹_›) n).ne ((h.empty P).symm.trans e)

end PeakForms
#print axioms PeakForms.small_power
#print axioms PeakForms.small_nonempty
