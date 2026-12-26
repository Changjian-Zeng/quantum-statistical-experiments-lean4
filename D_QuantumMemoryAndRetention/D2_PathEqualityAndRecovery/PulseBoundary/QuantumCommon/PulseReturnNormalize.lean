import QuantumCommon.PulseReturnBaseline
import QuantumCommon.PulseRecoverState

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def pulseNormalize (L R : Matrix ι ι ℂ) (z : ℂ) :=
  R * exp (-(z/2) • L)

theorem pulse_normalize_state {L : Matrix ι ι ℂ} (hl : star L = L)
    (R : Matrix ι ι ℂ) (u : ℝ) :
    let V := pulseNormalize L R (1+(u:ℂ)*Complex.I)
    V * pulseState L * Vᴴ = (trace (exp L))⁻¹ • (R * Rᴴ) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  let c : ℂ := -((1+(u:ℂ)*Complex.I)/2)
  have hc : c + 1 + star c = 0 := by
    simp [c]
    ring
  have he : exp (c • L) * exp L * star (exp (c • L)) = 1 := by
    rw [star_exp,star_smul,hl,← exp_add_of_commute ((Commute.refl L).smul_left c),
      show c • L + L = (c+1) • L by rw [add_smul,one_smul],
      ← exp_add_of_commute (((Commute.refl L).smul_left _).smul_right _),
      ← add_smul,hc,zero_smul,exp_zero]
  change R * exp (c • L) * ((trace (exp L))⁻¹ • exp L) * (R * exp (c • L))ᴴ = _
  rw [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_mul,Matrix.mul_assoc R,
    ← Matrix.mul_assoc _ _ Rᴴ,Matrix.mul_assoc R,← star_eq_conjTranspose,he,Matrix.mul_one]

theorem pulse_normalize_axis {H L : PulseSpace ι κ} {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ}
    {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}
    (h : PulseStrip H L Ω (pulseBaseline H A) X Y) (t : ℝ) :
    pulseNormalize L.1 (A (t*Complex.I)).1 (t*Complex.I) = X t ∧
    pulseNormalize L.2 (A (t*Complex.I)).2 (t*Complex.I) = Y t := by
  have hd : exp (-((t:ℂ)*Complex.I/2) • H) = star (pulseRotation H t) := by
    rw [pulse_rotation_adjoint h.left,pulseRotation,neg_smul,smul_neg]
  have he := h.samples t
  rw [pulseBaseline,hd,← mul_assoc,mul_eq_one_comm.mp (pulse_rotation_star h.left t),
    one_mul,pulseRotation,smul_neg,← neg_smul,pulse_exp_pair] at he
  exact ⟨congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩

end QuantumCommon
