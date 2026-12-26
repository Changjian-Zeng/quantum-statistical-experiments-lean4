import QuantumCommon.WinProj
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {W : Type} [Fintype W] [DecidableEq W] {S : Sq W}

theorem winResolution (hs : S.PosSemidef) :
    ∃ (a : W → ℝ) (E : W → Sq W), WinProj S a E := by
  let a := hs.1.eigenvalues
  let U : Sq W := (hs.1.eigenvectorUnitary : Sq W)
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hu' : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : S * U = U * realDiag a := by
    calc
      _ = (U * realDiag a * Uᴴ) * U := congrArg (· * U) (spec_eq hs.1)
      _ = _ := by rw [Matrix.mul_assoc,hu',Matrix.mul_one]
  let E := binEffects Uᴴ
  have hm (i : W) : S * E i = (a i : ℂ) • E i := by
    ext j k : 1
    have hj := congrArg (fun M : Sq W => M j i) he
    simp only [Matrix.mul_apply, realDiag, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hj
    simp only [E,binEffects,vecMulVec,Matrix.of_apply,Pi.star_apply,conjTranspose_apply,star_star,Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    rw [hj]
    ring
  refine ⟨a,E,hs.eigenvalues_nonneg, ?_,hm,?_,binEffects_psd _⟩
  · rw [show E = binEffects Uᴴ from rfl,binEffects_sum,conjTranspose_conjTranspose,hu]
  · intro i
    have h := congrArg Matrix.conjTranspose (hm i)
    rwa [conjTranspose_mul,conjTranspose_smul,hs.1.eq,(binEffects_psd Uᴴ i).1.eq,
      Complex.star_def,Complex.conj_ofReal] at h

theorem winProj_expand {a : W → ℝ} {E : W → Sq W} (h : WinProj S a E) :
    S = ∑ i, (a i : ℂ) • E i := by
  simp_rw [← h.mul]
  rw [← Matrix.mul_sum,h.sum,Matrix.mul_one]

theorem winProj_trace {D : Sq W} {a b : W → ℝ} {E H : W → Sq W}
    (h : WinProj S a E) (g : WinProj D b H) :
    (S*D).trace.re = ∑ i, ∑ j, (a i * (H j * E i).trace.re) * b j := by
  rw [trace_mul_comm,winProj_expand h,winProj_expand g, Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re]
  ring
end QuantumCommon
