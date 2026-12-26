import QuantumCommon.PulseWordRegularHalf
import QuantumCommon.PulseReturnNormalize

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Λ : Set ℂ} {L : Matrix ι ι ℂ}

theorem pulseRegular.normalize {A : ℂ → Matrix ι ι ℂ}
    (hA : pulseRegular Λ A) (hl : star L = L) :
    pulseRegular Λ (fun z => pulseNormalize L (A z) z) := by
  simpa only [pulseNormalize,neg_div] using hA.mul (pulseRegular.negHalf hl)

theorem pulseRegular.inverse {D : ℂ → Matrix ι ι ℂ}
    (hD : pulseRegular Λ D) (hl : star L = L) :
    pulseRegular Λ (fun z => NormedSpace.exp ((z/2) • L) * D z) :=
  (pulseRegular.half hl).mul hD

theorem pulse_normalize_right (L : Matrix ι ι ℂ) (z : ℂ)
    {A D : Matrix ι ι ℂ} (h : A*D = 1) :
    pulseNormalize L A z * (exp ((z/2) • L) * D) = 1 := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  rw [pulseNormalize, Matrix.mul_assoc, ← Matrix.mul_assoc (exp _), neg_smul,
    ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero,
    Matrix.one_mul, h]

theorem pulse_normalize_left (L : Matrix ι ι ℂ) (z : ℂ)
    {A D : Matrix ι ι ℂ} (h : A*D = 1) :
    exp ((z/2) • L) * D * pulseNormalize L A z = 1 :=
  mul_eq_one_comm.mp (pulse_normalize_right L z h)

end QuantumCommon
