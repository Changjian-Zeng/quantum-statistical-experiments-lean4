import QuantumCommon.PulseRecoverLimit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem pulse_recover_pair {r : ℕ} (V W : Fin r → Matrix κ ι ℂ) :
    pulseInner V W = trace (∑ j, W j * (V j)ᴴ) := by
  rw [trace_sum]
  unfold pulseInner
  apply Finset.sum_congr rfl
  intro i _
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem pulse_recover_diff_trace {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hr : R.PosSemidef) :
    pulseInner (fun j => K.kraus j * CFC.sqrt R)
      (fun j => (K.kraus j * A - D * K.kraus j) * CFC.sqrt R) =
    trace (R * A) - trace (K.apply R * D) := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1
  have hp (Z : Matrix κ ι ℂ) (j) :
      Z * CFC.sqrt R * (K.kraus j * CFC.sqrt R)ᴴ = Z * R * (K.kraus j)ᴴ := by
    rw [conjTranspose_mul,hh.eq,← Matrix.mul_assoc, Matrix.mul_assoc Z (CFC.sqrt R) (CFC.sqrt R),
      CFC.sqrt_mul_sqrt_self _ hr.nonneg]
  have hs :
      (∑ j, (K.kraus j * A - D * K.kraus j) * R * (K.kraus j)ᴴ) =
      K.apply (A*R) - D * K.apply R := by
    change _ = (∑ j, K.kraus j * (A*R) * (K.kraus j)ᴴ) - D * ∑ j, K.kraus j * R * (K.kraus j)ᴴ
    simp only [Matrix.mul_sum,← Finset.sum_sub_distrib,Matrix.sub_mul,Matrix.mul_assoc]
  rw [pulse_recover_pair]
  simp only [hp]
  rw [hs,trace_sub,K.apply_trace,trace_mul_comm A,trace_mul_comm D]

theorem pulse_recover_diff {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hr : R.PosSemidef) (ht : trace (R*A) = trace (K.apply R * D)) :
    pulseInner (fun j => K.kraus j * CFC.sqrt R)
      (fun j => (K.kraus j * A - D * K.kraus j) * CFC.sqrt R) = 0 := by
  rw [pulse_recover_diff_trace K hr,ht,sub_self]

end QuantumCommon
