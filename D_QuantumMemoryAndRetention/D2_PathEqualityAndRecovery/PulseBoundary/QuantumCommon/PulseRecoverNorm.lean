import QuantumCommon.PulseRecoverDerivative
import QuantumCommon.PulseRecoverEdge

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

theorem pulse_recover_left (hr : R.PosSemidef)
    {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}
    (hx : Xᴴ * X = 1) (hy : Y * Yᴴ = 1) :
    pulseInner (fun j => Yᴴ * K.kraus j * X * CFC.sqrt R)
      (fun j => Yᴴ * K.kraus j * X * CFC.sqrt R) = trace R := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1
  have hp (j) :
      (Yᴴ * K.kraus j * X * CFC.sqrt R) * (Yᴴ * K.kraus j * X * CFC.sqrt R)ᴴ =
      Yᴴ * (K.kraus j * (X*R*Xᴴ) * (K.kraus j)ᴴ) * Y := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hh.eq]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (CFC.sqrt R) (CFC.sqrt R),
      CFC.sqrt_mul_sqrt_self _ hr.nonneg]
    simp only [Matrix.mul_assoc]
  rw [pulse_recover_pair]
  simp only [hp,← Matrix.sum_mul,← Matrix.mul_sum]
  change trace (Yᴴ * K.apply (X*R*Xᴴ) * Y) = _
  rw [trace_mul_cycle,hy,Matrix.one_mul,K.apply_trace,trace_mul_cycle,hx,Matrix.one_mul]

theorem pulse_recover_right {L U : Matrix ι ι ℂ} {E M : Matrix κ κ ℂ}
    (hu : U * Uᴴ = 1) (hb : K.apply (L * Lᴴ) ≤ M * Mᴴ)
    (he : (E*M) * (E*M)ᴴ = S) :
    pulseInner (fun j => E * K.kraus j * L * U)
      (fun j => E * K.kraus j * L * U) ≤ trace S := by
  rw [pulse_recover_pair]
  have hh := (Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (pulse_recover_edge K hu hb he))).trace_nonneg
  rwa [trace_sub,sub_nonneg] at hh

end QuantumCommon
