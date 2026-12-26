import PinOrdPlus
import ScaledFraction
import GaugeProduct
import MatrixAdd

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}
open WordFixed AnchorLift PinOrd
variable {G : Type} [Fintype G] [DecidableEq G]

variable {A : Sq D} {B : Sq G}

theorem mass_angle (p : A.PosDef) (s : ℝ) :
    massPower A (-s) = atAnglePower A (-2*s) ∧ (massPower A (-s)).PosDef := by
  obtain ⟨U,fu,x,P,h⟩ := atAngle_spectrum p.posSemidef
  have t := mass_complete p h
  obtain ⟨e,q,_⟩ := AnchorLift.angle_fraction h t p.posSemidef (-s)
  have a : binEval P x = A := by simpa only [binEval,Complex.coe_smul] using h.expand
  have d : massPower A (-s) = atAnglePower A (2*(-s)) := by
    rw [e]
    conv_lhs => rw [← a]
    exact mass_power ⟨h.herm,h.idem,h.orth,t⟩ h.pos _
  rw [d]
  exact ⟨by rw [show 2*(-s) = -2*s by ring],q⟩

theorem mass_product (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    massPower (A ⊗ₖ B) s = massPower A s ⊗ₖ massPower B s := by
  obtain ⟨P,x,p,hx,a⟩ := mass_spectrum ha
  obtain ⟨Q,y,q,hy,b⟩ := mass_spectrum hb
  rw [← a,← b,mass_power p hx,mass_power q hy,product_eval,product_eval,
    mass_power (product_family p q) (fun i => mul_pos (hx i.1) (hy i.2))]
  congr 1
  funext i
  exact Real.mul_rpow (hx i.1).le (hy i.2).le

theorem mass_exp (x s : ℝ) :
    massPower (exp x • (1:Sq D)) (-s) = exp (-s*x) • (1:Sq D) := by
  obtain ⟨P,_,p,_,_,_⟩ := unit_spectrum (Matrix.PosSemidef.one : (1:Sq D).PosSemidef)
  have line (a : ℝ) : binEval P (fun _ => a) = a • (1:Sq D) := by
    rw [binEval,← Finset.smul_sum,p.total]
  rw [← line,mass_power p (fun _ => exp_pos x),line,← Real.exp_mul,mul_comm x]

theorem mass_unit (ha : A.PosDef) : massPower A (-1) = A⁻¹ := by
  obtain ⟨U,fu,x,P,h⟩ := atAngle_spectrum ha.posSemidef
  obtain ⟨e,_,q⟩ := AnchorLift.angle_fraction h (mass_complete ha h) ha.posSemidef 1
  have a : atAnglePower A (2*1) = A := by
    rw [e]
    simpa only [binEval,Complex.coe_smul,Real.rpow_one] using h.expand
  rw [(mass_angle ha 1).1,← q,a]

theorem fractional_order {T : Sq D} (ha : A.PosDef) (ht : T.PosDef) (h : A ≤ T)
    {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    massPower T (-s) ≤ massPower A (-s) ∧ massPower A s ≤ massPower T s := by
  obtain ⟨x,y⟩ := scaled_fraction (L := (1:Sq D)) (r := 0) ha ht (by simp)
    (by simpa using h) hs hu
  simp only [Matrix.one_mul,Matrix.mul_one,conjTranspose_one,mul_zero,exp_zero,one_smul] at x y
  rw [(mass_angle ha s).1,(mass_angle ht s).1]
  refine ⟨y,?_⟩
  have a := (mass_angle ha (-s)).1
  have b := (mass_angle ht (-s)).1
  rw [neg_neg,neg_mul_neg] at a b
  rwa [a,b]

end PinRev
#print axioms PinRev.mass_angle
#print axioms PinRev.mass_product
#print axioms PinRev.mass_exp
#print axioms PinRev.mass_unit
#print axioms PinRev.fractional_order