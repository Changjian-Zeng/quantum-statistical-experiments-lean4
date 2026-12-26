import SymmetricRoots
import SymmetricTop
import FactorRemoval
import UniformValue

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L]

theorem ordinary_symmetric_top (r : Ordinary v g) (X : Packet L) [Nonempty X.D] (n : ℕ) :
    symRadius v g (symPacket X n) = (symRadius v g X) ^ n := by
  have : Nonempty (symPacket X n).D := sym_inhabited X n
  have : Nonempty ↥(typeSet X.D n) := (type_nonempty X.D n).to_subtype
  obtain ⟨x,px,_,m,tx,_⟩ := trace_list r X
  obtain ⟨z,pz,_,b,tz,_⟩ := trace_list r (symPacket X n)
  obtain ⟨e,h⟩ := symmetric_roots m px n b pz
  apply (Real.rpow_left_inj (sym_nonneg r _) (pow_nonneg (sym_nonneg r X) n) r.degree.ne').mp
  rw [tz,peak_transport (y:=symList x n) e h, symList_peak px n,← tx]
  rw [← rpow_natCast_mul (sym_nonneg r X),mul_comm (n:ℝ) (∑ l,v l),rpow_mul_natCast (sym_nonneg r X)]

end ExteriorPowers
#print axioms ExteriorPowers.ordinary_symmetric_top
