import QuantumCommon.Choi

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

theorem pulse_recover_sum (hr : R.PosSemidef) :
    (∑ j, (K.kraus j * CFC.sqrt R) * (K.kraus j * CFC.sqrt R)ᴴ) = K.apply R := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1
  change _ = ∑ j, K.kraus j * R * (K.kraus j)ᴴ
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [conjTranspose_mul,hh.eq,← Matrix.mul_assoc,Matrix.mul_assoc (K.kraus j) (CFC.sqrt R) (CFC.sqrt R),
    CFC.sqrt_mul_sqrt_self _ hr.nonneg]

theorem pulse_recover_boundary (hr : R.PosSemidef) (ht : trace R = trace S)
    (hb : (∑ j, (K.kraus j * CFC.sqrt R) * (K.kraus j * CFC.sqrt R)ᴴ) ≤ S) :
    K.apply R = S := by
  rw [pulse_recover_sum K hr] at hb
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)
  exact (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp (by rw [trace_sub,K.apply_trace,ht,sub_self]))).symm

theorem pulse_recover_intertwine (hr : R.PosDef)
    {τ : Type} {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix κ κ ℂ}
    (hy : ∀ t, Y t * (Y t)ᴴ = 1)
    (hf : ∀ t j, (Y t)ᴴ * K.kraus j * X t * CFC.sqrt R = K.kraus j * CFC.sqrt R) :
    ∀ t j, K.kraus j * X t = Y t * K.kraus j := by
  intro t j
  have he := congrArg (fun M : Matrix κ ι ℂ => Y t * M * CFC.sqrt R * R⁻¹) (hf t j)
  simp only [← Matrix.mul_assoc,hy,Matrix.one_mul] at he
  have hi := Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hr.isUnit)
  have hl : CFC.sqrt R * (CFC.sqrt R * R⁻¹) = 1 := by
    rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ hr.posSemidef.nonneg,hi]
  simpa only [Matrix.mul_assoc,hl,Matrix.mul_one] using he

end QuantumCommon
