import QuantumCommon.FcFaceScale

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

theorem fcFace_slope_mul {x : ℝ} (hx : 0 < x) (hw : 0 < w) (s : ℝ) :
    w * winSlope x (w*s) = winSlope (x^w) s := by
  by_cases hs : s = 0
  · simp [hs,winSlope,Real.log_rpow hx]
  rw [winSlope,winSlope,ite_eq_right (mul_ne_zero hw.ne' hs),ite_eq_right hs,
    Real.rpow_mul hx.le,mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]

theorem fcFace_slope_order {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (s : ℝ) :
    winSlope x s ≤ winSlope y s := by
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  exact (winSlope_strict hx hl s).le

omit [DecidableEq I] in
theorem fcFace_curve_order (u : WinFace X) {a b r : ℝ}
    (h : ∀ i, a * winSlope (c * (u.weakPos.1.eigenvalues i)⁻¹) r ≤
      b * winSlope (d * (u.weakPos.1.eigenvalues i)⁻¹) s) :
    (b • altCurve u d s - a • altCurve u c r).PosSemidef := by
  have he := binEval_mono
    (binEffects_psd ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J)) h
  simpa only [altCurve,binEval,mul_smul,Finset.smul_sum] using he

theorem fcFace_dual_scale (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) {A B : Sq v.W} {a b : ℝ}
    (h : (a • A - b • B).PosSemidef) :
    (a • winDual C A - b • winDual C B).PosSemidef := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  have he : (meanDualApply Ψ (a • A - b • B)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => h.conjTranspose_mul_mul_same (Ψ.kraus i)
  rw [winDual_eq,winDual_eq]
  simpa only [meanDualApply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.sum_sub_distrib,Finset.smul_sum] using he

/-- Interpolate from the inner sample w*s. Both signs of the exponent
    and both signs of the logarithmic scale are allowed. -/
theorem fcFace_geo_step (hx : ∀ i, IsQuantumState (X i)) (u : WinFace X) (v : WinFace Y)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v)
    (hw : 0 < w) (hu : w ≤ 1)
    (hl : ∀ j, log ((v.weakPos.1.eigenvalues j)⁻¹) - t ≤ L)
    (he : (1-w)*L ≤ ε)
    (h : (altPath u v (exp t) (w*s) C).PosSemidef) :
    (altPath u v (exp (t+ε)) s C).PosSemidef := by
  have h₁ : (altCurve u 1 s - w • altCurve u 1 (w*s)).PosSemidef := by
    rw [← one_smul ℝ (altCurve u 1 s)]
    apply fcFace_curve_order
    intro i
    have hpos := inv_pos.mpr (u.weakPos.eigenvalues_pos i)
    have hbase := one_le_inv₀ (u.weakPos.eigenvalues_pos i) |>.mpr (by
      exact (le_altMaximum u i).trans (altMaximum_le_one hx u))
    rw [one_mul,one_mul,fcFace_slope_mul hpos hw]
    apply fcFace_slope_order (Real.rpow_pos_of_pos hpos w)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hu
  have h₂ : (w • altCurve v (exp t)⁻¹ (w*s) -
      (1:ℝ) • altCurve v (exp (t+ε))⁻¹ s).PosSemidef := by
    apply fcFace_curve_order
    intro j
    have hj := inv_pos.mpr (v.weakPos.eigenvalues_pos j)
    have hpos := mul_pos (inv_pos.mpr (exp_pos t)) hj
    have hpos' := mul_pos (inv_pos.mpr (exp_pos (t+ε))) hj
    rw [one_mul,fcFace_slope_mul hpos hw]
    apply fcFace_slope_order hpos'
    rw [← Real.log_le_log_iff hpos' (Real.rpow_pos_of_pos hpos w),Real.log_rpow hpos,
      Real.log_mul (inv_pos.mpr (exp_pos _)).ne' hj.ne',
      Real.log_mul (inv_pos.mpr (exp_pos _)).ne' hj.ne',Real.log_inv (exp _),Real.log_inv (exp _),
      Real.log_exp,Real.log_exp]
    linarith only [he,mul_le_mul_of_nonneg_left (hl j) (sub_nonneg.mpr hu)]
  have hd := fcFace_dual_scale u v hC h₂
  have hh := (h₁.add (h.smul hw.le)).add hd
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hh
  unfold altPath
  module

end QuantumCommon
