import OrdinaryLaw
import FormBase

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    {g : Packet L → ℝ}

def IsometricOrder (g : Packet L → ℝ) : Prop :=
  ∀ (X Y : Packet L) (U : Matrix Y.D X.D ℂ), Uᴴ*U = 1 →
    (∀ i, U * X.val i * Uᴴ ≤ Y.val i) → g X ≤ g Y

def StretchOrder (g : Packet L → ℝ) : Prop :=
  ∀ (X Y : Packet L) (V : Matrix Y.D X.D ℂ), 1 ≤ Vᴴ*V →
    (∀ i, V * X.val i * Vᴴ ≤ Y.val i) → g X ≤ g Y

omit [DecidableEq O] in
theorem polar_frame {V : Matrix O D ℂ} (hv : 1 ≤ Vᴴ*V) :
    let K := CFC.sqrt (Vᴴ*V)
    K.PosDef ∧ 1 ≤ Kᴴ*K ∧ ∃ U : Matrix O D ℂ, Uᴴ*U = 1 ∧ U*K = V := by
  intro K
  have p : (Vᴴ * V).PosDef := by
    simpa using Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hv)
  have kg : Kᴴ * K = Vᴴ*V := form_root_gram p
  have ki : K * K⁻¹ = 1 := form_root_mul_inv p
  refine ⟨form_sqrt_pos p,hv.trans_eq kg.symm,V * K⁻¹,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,← kg,
      Matrix.mul_assoc Kᴴ,ki,Matrix.mul_one,← conjTranspose_mul,ki,conjTranspose_one]
  · rw [Matrix.mul_assoc,mul_eq_one_comm.mp ki,Matrix.mul_one]

theorem stretch_order (a : IsometricOrder g) (h : Expanding g) : StretchOrder g := by
  intro X Y V hv le
  let K := CFC.sqrt (Vᴴ*V)
  obtain ⟨kp,kg,U,hu,e⟩ : K.PosDef ∧ 1 ≤ Kᴴ*K ∧
      ∃ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 ∧ U*K = V := polar_frame hv
  let Z (i : L) := K * X.val i * Kᴴ
  have zp (i : L) : (Z i).PosDef := by
    have p := (X.hp i).posSemidef.mul_mul_conjTranspose_same K
    exact p.posDef_iff_isUnit.mpr ((kp.isUnit.mul (X.hp i).isUnit).mul
      (kp.posSemidef.isHermitian.eq.symm ▸ kp.isUnit))
  refine le_trans (h X.hp zp K kg (fun _ => rfl)) (a (packetOf Z zp) Y U hu ?_)
  intro i
  change U * (K * X.val i * Kᴴ) * Uᴴ ≤ Y.val i
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc _ Kᴴ,
    ← conjTranspose_mul,e]
  exact le i

end CongruentForms
#print axioms CongruentForms.IsometricOrder
#print axioms CongruentForms.StretchOrder
#print axioms CongruentForms.polar_frame
#print axioms CongruentForms.stretch_order
