import QuantumCommon.WinMixCore
import QuantumCommon.WinProj

/-! Solving the tensor equation and evaluating its score for mixed data. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {A P : Sq U} {J : Matrix U Unit ℂ} {S D : Sq W} {α β : W → ℝ} {E H : W → Sq W}
    {v : ℝ}

theorem winMix_solve (hA : A.PosSemidef) (hP : P * P = P)
    (hS : WinProj S α E) (hD : WinProj D β H) (hv : 0 ≤ v) :
    winSolve (P ⊗ₖ S) (A ⊗ₖ D) v (winMix A P α β E H v) := by
  have he : (∑ i, ∑ j, H j * (E i * S)) = S := by
    simp only [← Matrix.sum_mul, hD.sum, Matrix.one_mul, hS.sum]
  unfold winSolve winMix
  simp only [Matrix.sum_mul, Matrix.mul_sum, smul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i, ∑ j, P ⊗ₖ (H j * (E i * S)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      exact winMixPart_tensor hA hP hv (hS.nonneg i) (hD.nonneg j) (hS.mul' i) (hD.mul j)
    _ = P ⊗ₖ (∑ i, ∑ j, H j * (E i * S)) := by
      ext p q : 1
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    _ = _ := by rw [he]

theorem winMix_read (hA : A.PosSemidef) (hJ : Jᴴ * J = 1) {t : ℝ} (ht : 0 ≤ t) :
    ((J * Jᴴ) * ((1 + (t:ℂ) • A)⁻¹ * (J * Jᴴ))).trace = (winRead A J t : ℂ) := by
  let R := (1 + (t:ℂ) • A)⁻¹
  have hp : R.PosSemidef := (winMix_pos hA ht).inv.posSemidef
  have hi := (Complex.nonneg_iff.mp ((hp.conjTranspose_mul_mul_same J).diag_nonneg
    (i := ()))).2
  have hr : (Jᴴ * R * J).trace = (winRead A J t : ℂ) := by
    rw [Matrix.trace, Fintype.sum_unique, diag_apply]
    apply Complex.ext
    · rfl
    · exact hi.symm
  have he : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  change ((J * Jᴴ) * (R * (J * Jᴴ))).trace = _
  rw [trace_mul_comm, Matrix.mul_assoc R, he, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, hr]

theorem winMix_score (hA : A.PosSemidef) (hJ : Jᴴ * J = 1)
    (hS : WinProj S α E) (hD : WinProj D β H) (hv : 0 ≤ v) :
    winScore ((J * Jᴴ) ⊗ₖ S) (winMix A (J * Jᴴ) α β E H v) =
      ∑ i, ∑ j, (α i * (H j * E i).trace.re) * winRead A J (v * (β j / α i)) := by
  simp only [winScore, winMix, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_kronecker_mul, trace_kronecker, trace_mul_comm S, Matrix.mul_assoc (H j),
    hS.mul' i, Matrix.mul_smul, trace_smul, smul_eq_mul]
  by_cases ha : α i = 0
  · simp [ha]
  rw [winMixPart, ite_eq_right ha, winMix_read hA hJ
    (mul_nonneg hv (div_nonneg (hD.nonneg j) (hS.nonneg i))),
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_comm]

end QuantumCommon
