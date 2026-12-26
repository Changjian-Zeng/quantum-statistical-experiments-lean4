import QuantumCommon.AtForwardCompress

/-! A two-row trace estimate with a common angle tag for both coordinates. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000
variable {O H D : Type} [Fintype O] [Fintype H] [Fintype D] [DecidableEq O]
  {U V : Matrix O H ℂ} {a b : ℝ}
  {Y w : Fin 2 → Sq O} {Q : Fin 2 → D → Sq O} {F : D → Sq O}
  {v : Fin 2 → D → ℝ} {d : D → ℝ}

theorem atForward_test_piece (hu : (U*Uᴴ).trace = 1) (hv : (V*Vᴴ).trace = 1)
    (ha : 0 < a) (hb : 0 < b)
    (h0 : (a:ℂ) • (U*Uᴴ) ≤ Y 0) (h1 : (b:ℂ) • (V*Vᴴ) ≤ Y 1)
    (h : AtAngleTags Y w Q F v d) (j : D) :
    let W := atAngleU (F j) (Q 1 j) (d j)
    ‖(Uᴴ*W*V).trace‖ ≤
      min 1 (sqrt ( (F j).trace.re*v 0 j/a)) *
      min 1 (sqrt ( (F j).trace.re*v 1 j/b)) := by
  intro W
  let R := atAngleF (F j) (Q 1 j) (d j)
  have z := h.ha j
  have he : F j * Y 0 = (v 0 j:ℂ) • F j := by
    calc
      _ = F j * (Q 0 j * Y 0) := by rw [← Matrix.mul_assoc,z.EP]
      _ = _ := by rw [h.hv,Matrix.mul_smul,z.EP]
  have hf : R * Y 1 = (v 1 j:ℂ) • R := by
    calc
      _ = R * (Q 1 j * Y 1) := by rw [← Matrix.mul_assoc,z.FQ]
      _ = _ := by rw [h.hv,Matrix.mul_smul,z.FQ]
  have hx := atForward_projection_mass hu ha h0 z.eH z.e2 he
  have hy := atForward_projection_mass hv hb h1 z.FH z.F2 hf
  rw [z.trF] at hy
  have hA : (F j * U)ᴴ * (W*V) = Uᴴ*W*V := by
    rw [conjTranspose_mul, z.eH.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (F j) W, z.EU, Matrix.mul_assoc]
  have hB : (W*V)ᴴ * (W*V) = (R*V)ᴴ * (R*V) := by
    rw [conjTranspose_mul, conjTranspose_mul, z.FH.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, Matrix.mul_assoc Vᴴ R,
      ← Matrix.mul_assoc R R, z.F2]
    rfl
  have hc := atForward_rect_norm (F j*U) (W*V)
  rw [hA, hB] at hc
  exact hc.trans (mul_le_mul hx hy (sqrt_nonneg _) ((sqrt_nonneg _).trans hx))

theorem atForward_test (hu : (U*Uᴴ).trace = 1) (hv : (V*Vᴴ).trace = 1)
    (ha : 0 < a) (hb : 0 < b)
    (h0 : (a:ℂ) • (U*Uᴴ) ≤ Y 0) (h1 : (b:ℂ) • (V*Vᴴ) ≤ Y 1)
    (h : AtAngleTags Y w Q F v d) :
    ‖(Uᴴ*V).trace‖ ≤ ∑ j, d j * min 1 (sqrt ((F j).trace.re*v 0 j/a)) *
      min 1 (sqrt ((F j).trace.re*v 1 j/b)) := by
  have hs := atForward_support ha h0 (h.hsZ 0)
  have ht := atForward_support hb h1 (h.hsZ 1)
  have hs' := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul,(h.hs 0).eq] at hs'
  have eq : Uᴴ*V = Uᴴ*(w 0*w 1)*V := by
    rw [← Matrix.mul_assoc Uᴴ, hs', Matrix.mul_assoc,ht]
  rw [eq,h.hpart,Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,norm_mul,
    Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (h.ha j).pos.le,mul_assoc (d j)]
  exact mul_le_mul_of_nonneg_left (atForward_test_piece hu hv ha hb h0 h1 h j)
    (h.ha j).pos.le

end QuantumCommon
