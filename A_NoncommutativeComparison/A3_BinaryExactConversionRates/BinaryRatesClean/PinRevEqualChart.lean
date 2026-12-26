import PinRevEqualTransfer
import PinRevEqualLift
import FaithfulPair
import PinOrdTransfer

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}
open WordFixed AnchorLift PinOrd
variable {G : Type} [Fintype G] [DecidableEq G]

open SlopeForms ArcOrder
variable {Z : Fin 2 → Sq D} {B : Fin 2 → Sq G}
variable (hz : ∀ i, IsQuantumState (Z i))
    (hZ : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (u : Charts Z)
include hz hZ

theorem chart_mass_value (i : Fin 2) (s : ℝ) :
    u.form i s = massPower (u.form i (-1)) (-s) := by
  have hp := chart_definite u hz i (-1)
  have e : Z i * u.H = (↑(1:ℝ):ℂ) • (u.H * u.form i (-1)) := by
    rw [Complex.ofReal_one,one_smul,← faithful_restore hz hZ u i,Matrix.mul_assoc _ u.Hᴴ,
      u.hi,Matrix.mul_one]
  have t := scaled_power (hz i).1 hp.posSemidef zero_lt_one e s
  rw [Real.one_rpow,one_smul] at t
  rw [u.form_restore hz i s,(mass_angle hp s).1,Matrix.mul_assoc,← t,← Matrix.mul_assoc,
    u.hi,Matrix.one_mul]

theorem unit_row (i : Fin 2) :
    (unitInput u hz).val i = u.form i (-1) := by
  have a : (unitInput u hz).val i = (u.form i 1)⁻¹ :=
    sample_plus u hz id (fun _ => 1) i
  rw [a,chart_mass_value hz hZ u i 1,mass_unit (chart_definite u hz i (-1)),
    plus_inv_inv (chart_definite u hz i (-1))]

theorem unit_lift (a : L → Fin 2) (w : L → ℝ) :
    activeLift w a (unitInput u hz) = sample u hz a w := by
  unfold activeLift sample
  congr 1
  funext i
  change CFC.sqrt (massPower ((unitInput u hz).val (a i)) (-w i)) =
    CFC.sqrt (u.form (a i) (w i))
  rw [unit_row hz hZ,chart_mass_value hz hZ u (a i) (w i)]
  rfl

omit hz hZ in
theorem swap_unitary (v : Charts (swapPair Z)) :
    ∃ U : Matrix v.F u.F ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ u.H * Uᴴ = v.H := by
  have p := v.common
  simp only [swapPair,Equiv.swap_apply_left,Equiv.swap_apply_right] at p
  have a : v.H * (v.Hᴴ * u.H) = u.H := by
    have b := meet_columns p u.common.2.2.2.1 u.common.2.2.1
    simpa only [Matrix.mul_assoc,u.hi,Matrix.mul_one] using congrArg (fun M => M * u.H) b
  have b : u.H * (u.Hᴴ * v.H) = v.H := by
    have c := meet_columns u.common p.2.2.2.1 p.2.2.1
    simpa only [Matrix.mul_assoc,v.hi,Matrix.mul_one] using congrArg (fun M => M * v.H) c
  refine ⟨v.Hᴴ * u.H,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,a,u.hi]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,b,v.hi]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,b]

omit hZ in
theorem swap_reading {f : Packet L → ℝ} (r : ClosedReading w f)
    (v : Charts (swapPair Z)) (a : L → Fin 2) :
    f (sample u hz (fun i => Equiv.swap (0:Fin 2) 1 (a i)) w) =
      f (sample v (swap_state hz) a w) := by
  obtain ⟨U,hu,hv,e⟩ := swap_unitary u v
  apply r.unitary U hu hv
  intro i
  let b := Equiv.swap (0:Fin 2) 1 (a i)
  change U * CFC.sqrt (u.form b (w i)) = CFC.sqrt (v.form (a i) (w i)) * U
  apply form_sqrt_unitary (chart_definite u hz _ _) (chart_definite v (swap_state hz) _ _) hu hv
  rw [u.form_restore hz,v.form_restore (swap_state hz),← e,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc _ (u.H * Uᴴ),
    Matrix.mul_assoc u.H,hu,Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rfl

end PinRev
#print axioms PinRev.chart_mass_value
#print axioms PinRev.unit_row
#print axioms PinRev.unit_lift
#print axioms PinRev.swap_unitary
#print axioms PinRev.swap_reading