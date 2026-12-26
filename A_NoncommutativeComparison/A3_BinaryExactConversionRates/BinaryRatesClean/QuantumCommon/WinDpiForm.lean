import QuantumCommon.WinDpiBase

/-! A solution is optimal for the real quadratic objective, even at singular inputs. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {I : Type} [Fintype I] {S R X : Sq I} {v : ℝ}

def winForm (S R : Sq I) (v : ℝ) (Z X : Sq I) : ℝ :=
  winScore S (Zᴴ * X) + v * winScore R (X * Zᴴ)

theorem winScore_star (hs : S.IsHermitian) (Z : Sq I) :
    winScore S Zᴴ = winScore S Z := by
  have he : (S * Zᴴ).trace = star (S * Z).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hs.eq, trace_mul_comm]
  rw [winScore, winScore, he, Complex.star_def, Complex.conj_re]

theorem winForm_symm (hs : S.IsHermitian) (hr : R.IsHermitian) (v : ℝ) (Z X : Sq I) :
    winForm S R v Z X = winForm S R v X Z := by
  unfold winForm
  rw [← winScore_star hs (Zᴴ * X), ← winScore_star hr (X * Zᴴ)]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]

theorem winForm_nonneg [DecidableEq I] (hs : S.PosSemidef) (hr : R.PosSemidef) (hv : 0 ≤ v)
    (X : Sq I) : 0 ≤ winForm S R v X X := by
  have h₁ := (positive_trace_product hs (posSemidef_conjTranspose_mul_self X)).1
  have h₂ := (positive_trace_product hr (posSemidef_self_mul_conjTranspose X)).1
  exact add_nonneg (Complex.le_def.mp h₁).1 (mul_nonneg hv (Complex.le_def.mp h₂).1)

theorem winSolve_pair (hs : S.IsHermitian) (hx : winSolve S R v X) (Z : Sq I) :
    winForm S R v Z X = winScore S Z := by
  rw [← winScore_star hs Z]
  have h := congrArg (fun A : Sq I => (Zᴴ * A).trace.re) hx
  rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, ← Matrix.mul_assoc Zᴴ X S,
    trace_mul_comm (Zᴴ * X), trace_mul_comm Zᴴ (R * X), Matrix.mul_assoc R X Zᴴ,
    trace_mul_comm Zᴴ S] at h
  exact h

theorem winSolve_gap (hs : S.IsHermitian) (hr : R.IsHermitian)
    (hx : winSolve S R v X) (Z : Sq I) :
    winForm S R v (Z-X) (Z-X) =
      winForm S R v Z Z - 2 * winScore S Z + winScore S X := by
  have he : winForm S R v (Z-X) (Z-X) =
      winForm S R v Z Z - winForm S R v Z X - winForm S R v X Z + winForm S R v X X := by
    simp only [winForm, winScore, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      trace_sub, Complex.sub_re]
    ring
  rw [he, winForm_symm hs hr v X Z, winSolve_pair hs hx, winSolve_pair hs hx]
  ring

theorem winSolve_optimal [DecidableEq I] (hs : S.PosSemidef) (hr : R.PosSemidef) (hv : 0 ≤ v)
    (hx : winSolve S R v X) (Z : Sq I) :
    2 * winScore S Z - winForm S R v Z Z ≤ winScore S X := by
  have h := winForm_nonneg hs hr hv (Z-X)
  rw [winSolve_gap hs.1 hr.1 hx] at h
  linarith only [h]

end QuantumCommon
