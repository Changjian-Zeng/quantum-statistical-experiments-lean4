import PairSupport
import SourceColumns

noncomputable section

namespace WordFixed

open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent WindowBridge RegularBridge Real
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

def Charts.form (u : Charts Z) (i : Fin 2) (s : ℝ) : Sq u.F :=
  (u.J i)ᴴ * atAnglePower (u.X i) (-2*s) * u.J i

theorem Charts.form_eq (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2)
    {M : Type} [Fintype M] {v : M → ℝ} {S : M → Sq (u.D i)} (sp : AtSpectrum (u.X i) v S)
    (s : ℝ) : u.form i s = expo (effect (u.J i) S) (label v 0) s := by
  rw [form, expo_effect, log_label, sp.power (u.state hz i).1]
  have e (j : M) : v j ^ (-2*s/2) = exp (-s * log (v j)) := by
    rw [rpow_def_of_pos (sp.pos j)]
    congr 1
    ring
  simp only [atAngleEval, e, Complex.coe_smul, expo, binEval]

theorem Charts.form_restore (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2)
    (s : ℝ) : u.form i s = u.Hᴴ * atAnglePower (Z i) (-2*s) * u.H := by
  obtain ⟨M, fm, v, S, h⟩ := atAngle_spectrum (hz i).1
  have h' : AtSpectrum (u.X i) v (fun j => (u.A i)ᴴ * S j * u.A i) :=
    support_spectrum h ((u.range_eq i).trans (spectrum_support h).symm)
  have e : atAnglePower (u.X i) (-2*s) = (u.A i)ᴴ * atAnglePower (Z i) (-2*s) * u.A i := by
    rw [h'.power (u.state hz i).1, h.power (hz i).1]
    simp only [atAngleEval, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [form, e, ← u.factor i, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end WordFixed

#print axioms WordFixed.Charts.form
#print axioms WordFixed.Charts.form_eq
#print axioms WordFixed.Charts.form_restore
