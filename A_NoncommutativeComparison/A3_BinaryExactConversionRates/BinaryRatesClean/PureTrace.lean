import PairedBound
import OmegaTrace
import PairedTrace
import SourceConj

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def pureValue (A : Sq α) (B : Sq β) (x : α → ℂ) : ℝ :=
  (star (paired (star x) (omega β)) ⬝ᵥ
    ((((A⁻¹).map star) ⊗ₖ (B ⊗ₖ (1 : Sq β))) *ᵥ paired (star x) (omega β))).re

theorem pure_value [Nonempty β] {A : Sq α} (h : A.PosDef) (B : Sq β) (x : α → ℂ) :
    pureValue A B x = inverseForm A x * B.trace.re / (Fintype.card β : ℝ) := by
  rw [pureValue, paired_trace, source_conj h, omega_trace, ← mul_div_assoc,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_ofReal_mul]
  rfl

omit [DecidableEq α] in
theorem pure_unit [Nonempty β] (x : α → ℂ) (u : star x ⬝ᵥ x = 1) :
    star (paired (star x) (omega β)) ⬝ᵥ paired (star x) (omega β) = 1 :=
  paired_unit _ _ (source_unit x u) (omega_unit β)

end ExteriorPowers
#print axioms ExteriorPowers.pureValue
#print axioms ExteriorPowers.pure_value
#print axioms ExteriorPowers.pure_unit
