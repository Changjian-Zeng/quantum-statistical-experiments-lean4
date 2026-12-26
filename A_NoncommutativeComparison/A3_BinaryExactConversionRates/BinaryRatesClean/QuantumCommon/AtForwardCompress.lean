import QuantumCommon.AtForwardBound
import QuantumCommon.AtForwardPartial

/-! Rectangular purifications dominated by a target and their mass
    on its spectral subprojections. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2200000

variable {O H : Type} [Fintype O] [Fintype H]
  {U V : Matrix O H ℂ} {Y P : Sq O} {a b : ℝ}

theorem atForward_congr (h : (a:ℂ) • (U*Uᴴ) ≤ Y) (M : Sq O) :
    (a:ℂ) • ((M*U)*(M*U)ᴴ) ≤ M*Y*Mᴴ := by
  have hh := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same M
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at hh
  apply Matrix.le_iff.mpr
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using hh

theorem atForward_rect_dot (A B : Matrix O H ℂ) :
    (Aᴴ*B).trace = star (fun x : H × O => A x.2 x.1) ⬝ᵥ
      (fun x : H × O => B x.2 x.1) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply]

theorem atForward_rect_norm (A B : Matrix O H ℂ) :
    ‖(Aᴴ*B).trace‖ ≤ sqrt (Aᴴ*A).trace.re * sqrt (Bᴴ*B).trace.re := by
  rw [atForward_rect_dot, atForward_rect_dot A A, atForward_rect_dot B B,
    jdGram_size_sq, jdGram_size_sq, sqrt_sq (jdGram_size_nonneg _),
    sqrt_sq (jdGram_size_nonneg _)]
  exact jdGram_cauchy _ _

variable [DecidableEq O]

theorem atForward_support (ha : 0 < a) (h : (a:ℂ) • (U*Uᴴ) ≤ Y)
    (he : P*Y = Y) : P*U = U := by
  have hd := atForward_congr h (1-P)
  rw [Matrix.sub_mul 1 P Y, Matrix.one_mul, he, sub_self, Matrix.zero_mul] at hd
  have hz := le_antisymm hd ((posSemidef_self_mul_conjTranspose _).smul
    (show 0 ≤ (a:ℂ) by exact_mod_cast ha.le)).nonneg
  have ht := (smul_eq_zero.mp hz).resolve_left
    (show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne')
  have hx := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    (congrArg Matrix.trace ht |>.trans (Matrix.trace_zero _ _))
  rw [Matrix.sub_mul, Matrix.one_mul] at hx
  exact (sub_eq_zero.mp hx).symm

theorem atForward_projection_mass (hu : (U*Uᴴ).trace = 1)
    (ha : 0 < a) (h : (a:ℂ) • (U*Uᴴ) ≤ Y)
    (hp : P.IsHermitian) (hd : P*P = P) (he : P*Y = (b:ℂ) • P) :
    sqrt ((P*U)ᴴ*(P*U)).trace.re ≤ min 1 (sqrt (P.trace.re*b/a)) := by
  refine le_min ?_ ?_
  · have hq := Matrix.le_iff.mp (atAngle_proj_le isHermitian_one (Matrix.one_mul _)
      hp hd (Matrix.one_mul _))
    have hh := (Complex.nonneg_iff.mp
      (hq.conjTranspose_mul_mul_same U).trace_nonneg).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub,
      trace_mul_comm Uᴴ U,hu, Complex.sub_re,Complex.one_re,sub_nonneg] at hh
    rw [conjTranspose_mul, hp.eq, Matrix.mul_assoc, ← Matrix.mul_assoc P P,hd,
      ← Matrix.mul_assoc]
    exact (sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh⟩)
  · have ht := atForward_congr h P
    rw [he, Matrix.smul_mul, hp.eq, hd] at ht
    have hm := (Complex.nonneg_iff.mp (Matrix.le_iff.mp ht).trace_nonneg).1
    rw [trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, sub_nonneg] at hm
    apply sqrt_le_sqrt
    rw [le_div_iff₀ ha,trace_mul_comm,mul_comm,mul_comm P.trace.re]
    exact hm

end QuantumCommon
