import PinOrdLimitPowerResult
import PinTableData

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open StateWindow RegularBridge Real
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {P Q E F G : Sq I} {H β s : ℝ} {n : ℕ}

theorem power_half (p : P.PosDef) : massPower P (1/2) * massPower P (1/2) = P := by
  obtain ⟨A,m,a,t,e⟩ := mass_spectrum p
  rw [← e,mass_power a t,WindowBridge.spectral_mul a]
  congr 1
  funext i
  rw [← rpow_add (t i),show (1:ℝ)/2 + 1/2 = 1 by norm_num,rpow_one]

theorem PowerWindow.factor (p : P.PosDef) (q : Projector Q)
    (w : PowerWindow P Q E F G H β s n) :
    ∃ W : Sq (I × I), W * Wᴴ = StateWindow.tile (P*(G*G)) (G*G) ∧
      StateWindow.tile Q Q * W = W ∧ P*(G*G) ≤ exp (β*n) • P := by
  let S := massPower P (1/2)
  have h : Sᴴ = S := (mass_herm p _).eq
  have g : Q*G = G := by
    apply w.fp.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,w.fq.eq,Matrix.mul_assoc,w.fg,← Matrix.mul_assoc,q.square]
  have k : (G*S)*(G*S)ᴴ = P*(G*G) := by
    rw [conjTranspose_mul,h,w.gp.isHermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc G S,
      show S*S=P from power_half p,w.gm.eq,Matrix.mul_assoc]
  refine ⟨tile (G*S) G,?_,?_,?_⟩
  · rw [tile_conj,tile_mul,k,w.gp.isHermitian.eq]
  · rw [tile_mul,← Matrix.mul_assoc,g,w.gq.eq,g]
  · have t := w.bound.trans (smul_le_smul_of_nonneg_left q.bound (exp_pos _).le)
    have b := (Matrix.le_iff.mp t).mul_mul_conjTranspose_same S
    have c : S*(G*G) = (G*G)*S := mass_commute p (w.gm.mul_left w.gm).symm.eq _
    rw [h,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      c,Matrix.mul_assoc,show S*S=P from power_half p,(w.gm.mul_left w.gm).eq] at b
    exact Matrix.le_iff.mpr b

end PinOrd
#print axioms PinOrd.power_half
#print axioms PinOrd.PowerWindow.factor
