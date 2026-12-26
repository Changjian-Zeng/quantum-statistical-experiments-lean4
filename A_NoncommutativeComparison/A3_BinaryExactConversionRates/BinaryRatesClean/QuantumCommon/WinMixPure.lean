import QuantumCommon.WinMixDpi

/-! A projective auxiliary anchor leaves only one shift for each
weak-row eigenvalue. No basis vector is selected inside its range. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}
    {S D : Sq W} {α β : W → ℝ} {E H : W → Sq W}

theorem winMix_projective (hS : WinProj S α E) (hss : S * S = S) (i : W) :
    α i = 1 ∨ (α i:ℂ) • E i = 0 := by
  have he : ((α i:ℂ) - 1) • (S * E i) = 0 := by
    rw [sub_smul, one_smul, ← Matrix.mul_smul, ← hS.mul i, ← Matrix.mul_assoc,
      hss, sub_self]
  rcases smul_eq_zero.mp he with h|h
  · exact Or.inl (by exact_mod_cast sub_eq_zero.mp h)
  · exact Or.inr ((hS.mul i).symm.trans h)

theorem winMix_collapse (hS : WinProj S α E) (hss : S * S = S) (H : W → Sq W)
    (β : W → ℝ) (f : ℝ → ℝ) :
    (∑ i, ∑ j, (α i * (H j * E i).trace.re) * f (β j / α i)) =
      ∑ j, (H j * S).trace.re * f (β j) := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : S = ∑ i, (α i:ℂ) • E i := by
    simp_rw [← hS.mul]
    rw [← Matrix.mul_sum,hS.sum,Matrix.mul_one]
  rw [he,Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rcases winMix_projective hS hss i with h|h
  · rw [h,div_one]
  · have hz : α i * (H j * E i).trace.re = 0 := by
      rw [← Complex.re_ofReal_mul, ← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, h,
        Matrix.mul_zero, trace_zero, Complex.zero_re]
    rw [hz,zero_mul,zero_mul]

theorem winMix_pure (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    (hs : S.PosSemidef) (hd : D.PosSemidef)
    (hS : WinProj S α E) (hD : WinProj D β H) (hss : S * S = S)
    (h : Exact (fun i : Fin 2 => ![A,J * Jᴴ] i ⊗ₖ ![D,S] i)
      (fun i => ![B,L * Lᴴ] i ⊗ₖ ![D,S] i)) (v : ℝ) (hv : 0 < v) :
    (∑ j, (H j * S).trace.re * winRead B L (v * β j)) ≤
      ∑ j, (H j * S).trace.re * winRead A J (v * β j) := by
  have he := winMix_test hA hB hJ hL hs hd hS hD h v hv
  rwa [winMix_collapse hS hss H β (fun t => winRead B L (v * t)),
    winMix_collapse hS hss H β (fun t => winRead A J (v * t))] at he

end QuantumCommon
