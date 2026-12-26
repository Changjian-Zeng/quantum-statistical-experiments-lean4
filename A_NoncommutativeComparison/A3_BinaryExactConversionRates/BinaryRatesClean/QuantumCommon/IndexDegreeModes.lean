import QuantumCommon.IndexDegreeBracket
import Mathlib.Tactic.Module

/-! The change of the second constant coefficient under transposition. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

def indexDegree_mode (A B : Sq ι) : Sq ι := (1/2 : ℂ) • (A - Complex.I • B)

omit [Fintype ι] in
theorem indexDegree_mode_transpose (A B : Sq ι) :
    indexDegree_mode Aᵀ Bᵀ = (indexDegree_mode A B)ᵀ := by
  simp [indexDegree_mode]

theorem indexDegree_mode_bracket {A B : Sq ι} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    let D := indexDegree_mode A B
    D * Dᴴ - Dᴴ * D = (Complex.I/2) • (A * B - B * A) := by
  dsimp only [indexDegree_mode]
  have h : star (1/2 : ℂ) = 1/2 := by simp
  have hi : star Complex.I = -Complex.I := by simp
  rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_smul,ha.eq,hb.eq,h,hi]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
  module

theorem indexDegree_trace_flip (R H D : Sq ι) :
    (R * (H - Dᴴ * D)).trace - (Rᵀ * (Hᵀ - Dᵀᴴ * Dᵀ)).trace =
      (R * (D * Dᴴ - Dᴴ * D)).trace := by
  have he : Dᵀᴴ * Dᵀ = (D * Dᴴ)ᵀ := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,transpose_mul]
  rw [he,← transpose_sub,← transpose_mul, trace_transpose,trace_mul_comm (H - D * Dᴴ) R]
  simp only [Matrix.mul_sub, trace_sub]
  ring

variable {R A B : Sq (Fin 2)}

private theorem indexDegree_log_self (ha : A.PosDef) : (mlog A).IsHermitian := by
  obtain ⟨a,b,_,he⟩ := indexDegree_log_affine ha
  rw [he,IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_one,ha.1.eq]
  simp

theorem indexDegree_log_direction (hr : State R) (ha : A.PosDef) (hb : B.PosDef)
    (H : Sq (Fin 2)) :
    let D := indexDegree_mode (mlog (indexRelative R A)) (mlog (indexRelative R B))
    ∃ c : ℝ, 0 < c ∧ R.det * ((R * (H - Dᴴ * D)).trace -
        (Rᵀ * (Hᵀ - Dᵀᴴ * Dᵀ)).trace) =
      (Complex.I/2) * ((c : ℂ) * ((R*A*B).trace - (R*B*A).trace)) := by
  dsimp only
  obtain ⟨c,hc,hh⟩ := indexDegree_log_bracket hr ha hb
  refine ⟨c,hc,?_⟩
  rw [indexDegree_trace_flip,indexDegree_mode_bracket
    (indexDegree_log_self (indexRelative_pos hr.1 ha))
    (indexDegree_log_self (indexRelative_pos hr.1 hb)),
    Matrix.mul_smul,trace_smul,smul_eq_mul,mul_left_comm,hh]

theorem indexDegree_log_separation (hr : State R) (ha : A.PosDef) (hb : B.PosDef)
    (hne : (R*A*B).trace ≠ (R*B*A).trace) (H : Sq (Fin 2)) :
    let D := indexDegree_mode (mlog (indexRelative R A)) (mlog (indexRelative R B))
    (R * (H - Dᴴ * D)).trace ≠ (Rᵀ * (Hᵀ - Dᵀᴴ * Dᵀ)).trace := by
  dsimp only
  intro he
  obtain ⟨c,hc,hh⟩ := indexDegree_log_direction hr ha hb H
  rw [he,sub_self,mul_zero] at hh
  exact (mul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (sub_ne_zero.mpr hne))) hh.symm

theorem indexDegree_log_real_separation (hr : State R) (ha : A.PosDef) (hb : B.PosDef)
    (hne : (R*A*B).trace ≠ (R*B*A).trace) (H : Sq (Fin 2)) :
    let D := indexDegree_mode (mlog (indexRelative R A)) (mlog (indexRelative R B))
    (R * (H - Dᴴ * D)).trace.re ≠ (Rᵀ * (Hᵀ - Dᵀᴴ * Dᵀ)).trace.re := by
  intro D he
  have hreal : star (R * (D*Dᴴ - Dᴴ*D)).trace = (R * (D*Dᴴ - Dᴴ*D)).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hr.1.1.eq,conjTranspose_sub,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  have him := congrArg Complex.im hreal
  rw [Complex.star_def,Complex.conj_im] at him
  have hi : (R * (D*Dᴴ - Dᴴ*D)).trace.im = 0 := by linarith
  apply indexDegree_log_separation hr ha hb hne H
  apply sub_eq_zero.mp
  rw [indexDegree_trace_flip]
  apply Complex.ext _ hi
  change (R * (D*Dᴴ - Dᴴ*D)).trace.re = 0
  rw [← indexDegree_trace_flip R H D, Complex.sub_re,he,sub_self]

end QuantumCommon
