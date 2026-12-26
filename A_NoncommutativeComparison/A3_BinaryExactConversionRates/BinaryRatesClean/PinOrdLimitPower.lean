import PinOrdLimitModular
import ColumnRead
import ChartFactors

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real RegularBridge
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

def scaledPower (P : Sq I) (H s : ℝ) (n : ℕ) := exp (H*n*s) • massPower P s

structure PowerWindow (P Q E F G : Sq I) (H β s : ℝ) (n : ℕ) : Prop where
  gp : G.PosSemidef
  ge : Commute G E
  gm : Commute G P
  gf : Commute G F
  gq : Commute G Q
  fg : F*G = Q*E
  fp : F.PosDef
  fm : Commute F P
  fq : Commute F Q
  fe : Commute F E
  qi : Commute Q P⁻¹
  gg : (G*G).PosSemidef
  pgg : (P*(G*G)).PosSemidef
  bound : G*G ≤ exp (β*n) • Q
  weighted : P*(G*G) ≤ exp ((-H+2*β)*n) • Q
  inverse : G*G ≤ exp ((-H+2*β)*n) • (P⁻¹*Q)
  capped : F*Q*F ≤ exp (β*n) • Q
  expand : F*P*F = exp (2*H*n*s) • massPower P (1+2*s)
  recover : F*(G*G)*F = Q*E
  restore : F*(P*(G*G))*F = P*(Q*E)

theorem PowerWindow.size {P Q E F G : Sq I} {H β s : ℝ} {n : ℕ}
    (w : PowerWindow P Q E F G H β s n) (q : Q.trace.re ≤ exp ((H+2*β)*n)) :
    (F*Q*F).trace.re ≤ exp ((H+3*β)*n) := by
  have z := trace_order w.capped
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at z
  refine z.trans ((mul_le_mul_of_nonneg_left q (exp_pos _).le).trans ?_)
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

end PinOrd
#print axioms PinOrd.scaledPower
#print axioms PinOrd.PowerWindow
#print axioms PinOrd.PowerWindow.size
