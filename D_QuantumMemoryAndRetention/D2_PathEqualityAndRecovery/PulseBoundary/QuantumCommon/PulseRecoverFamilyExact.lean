import QuantumCommon.PulseRecoverFamilyEdge
import QuantumCommon.PulseRecoverEdge

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

theorem pulse_family_exact {U : ℂ → Matrix ι ι ℂ} {J : ℂ → Matrix κ κ ℂ}
    (hr : R.PosSemidef) (z : ℂ) {V : Matrix κ κ ℂ} (hj : J z * V = 1)
    (hk : K.apply R = S)
    (hf : pulseFamily K R U J z = fun j => K.kraus j * CFC.sqrt R) :
    K.apply (U z * R * (U z)ᴴ) = V * S * Vᴴ := by
  have hv := mul_eq_one_comm.mp hj
  have hw (j : Fin K.krausLen) :
      K.kraus j * (U z * CFC.sqrt R) = V * (K.kraus j * CFC.sqrt R) := by
    have h := congrArg (fun T => V * T) (congrFun hf j)
    simp only [pulseFamily,← Matrix.mul_assoc,hv,Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h
  rw [← pulse_family_root (U z) hr,← hk,← pulse_recover_sum K hr]
  change (∑ j, K.kraus j * (U z * CFC.sqrt R * (U z * CFC.sqrt R)ᴴ) * (K.kraus j)ᴴ) = _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hh := congrArg (fun T => T * Tᴴ) (hw j)
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using hh

end QuantumCommon
