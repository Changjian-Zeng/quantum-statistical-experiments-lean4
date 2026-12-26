import QuantumCommon.MeanDualHermitian

/-! A quadratic loss controls every two-outcome experiment. The
coefficient can depend on the probability mass of the tested event. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I] {R X Y E : Sq I}

theorem mean_pair_biscale (R X Y : Sq I) (c d : ℝ) :
    meanPair R ((c:ℂ) • X) ((d:ℂ) • Y) = (c*d) * meanPair R X Y := by
  unfold meanPair
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem mean_cauchy (hr : R.PosDef) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    meanPair R X Y ^ 2 ≤ meanPair R Y Y * meanPair R X X := by
  have hm (A : Sq I) (ha : A.IsHermitian) (t : ℝ) : ((t:ℂ) • A).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,ha.eq]
  rcases (mean_pair_pos hr hy).eq_or_lt with h|h
  · have hz := mean_pair_zero hr hy h.symm
    simp only [hz,meanPair,Matrix.mul_zero,trace_zero,Complex.zero_re,
      zero_pow (show 2 ≠ 0 by decide),zero_mul,le_refl]
  · have b := mean_pair_pos hr
      ((hm X hx (meanPair R Y Y)).sub (hm Y hy (meanPair R X Y)))
    rw [mean_pair_polar,mean_pair_scale,mean_pair_scale,mean_pair_biscale] at b
    apply le_of_mul_le_mul_left _ h
    linarith only [b]

theorem mean_test_lift (hr : R.PosDef) (he : E.PosSemidef)
    (hf : ((1 : Sq I) - E).PosSemidef) :
    ∃ Y : Sq I, Y.PosSemidef ∧ (R-Y).PosSemidef ∧
      ∀ X : Sq I, meanPair R X Y = (X*E).trace.re := by
  let H := mpow R (1/2)
  have hh : Hᴴ=H := (mpow_posDef hr _).1.eq
  have hs : H*H=R := (mean_sqrt_products hr).1
  have ht : H*mpow R (-1/2)=1 := (mean_sqrt_products hr).2.1
  have hu : mpow R (-1/2)*H=1 := (mean_sqrt_products hr).2.2.1
  refine ⟨H*E*H,?_,?_,?_⟩
  · simpa only [hh] using he.mul_mul_conjTranspose_same H
  · simpa only [hh,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hs]
      using hf.mul_mul_conjTranspose_same H
  · intro X
    rw [mean_pair_comm,meanPair,← Matrix.mul_assoc _ (H*E) H,← Matrix.mul_assoc _ H E,
      hu,Matrix.one_mul,Matrix.mul_assoc E H,ht,Matrix.mul_one,trace_mul_comm]

theorem mean_test_bound_sharp (hr : R.PosDef) (hx : X.IsHermitian)
    (he : E.PosSemidef) (hf : ((1 : Sq I) - E).PosSemidef) :
    (X*E).trace.re ^ 2 ≤ (R*E).trace.re * meanPair R X X := by
  obtain ⟨Y,hy,hd,h⟩ := mean_test_lift hr he hf
  rw [← h X,← h R,mean_pair_reference hr]
  exact (mean_cauchy hr hx hy.1).trans
    (mul_le_mul_of_nonneg_right (mean_pair_trace_bound hr hy hd) (mean_pair_pos hr hx))

theorem mean_test_bound (hr : R.PosDef) (hx : X.IsHermitian)
    (he : E.PosSemidef) (hf : ((1 : Sq I) - E).PosSemidef) :
    (X*E).trace.re ^ 2 ≤ R.trace.re * meanPair R X X := by
  obtain ⟨Y,hy,hd,h⟩ := mean_test_lift hr he hf
  rw [← h X]
  exact (mean_cauchy hr hx hy.1).trans
    (mul_le_mul_of_nonneg_right (mean_pair_bound hr hy hd) (mean_pair_pos hr hx))

theorem mean_test_centered (hr : R.PosDef) (hx : X.IsHermitian)
    (he : E.PosSemidef) (hf : ((1 : Sq I) - E).PosSemidef) :
    (X.trace.re - 2 * (X*E).trace.re) ^ 2 ≤ R.trace.re * meanPair R X X := by
  obtain ⟨Y,hy,hd,h⟩ := mean_test_lift hr he hf
  let Z := R - ((2:ℝ):ℂ) • Y
  have hz : Z.IsHermitian :=
    hr.1.sub (hy.smul (show (0:ℂ) ≤ ((2:ℝ):ℂ) by norm_num)).1
  have hzz : meanPair R Z Z ≤ R.trace.re := by
    dsimp only [Z]
    rw [mean_pair_polar,mean_pair_reference hr,mean_pair_scale,mean_pair_reference hr,
      trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_re]
    linarith only [mean_pair_trace_bound hr hy hd]
  have gx : meanPair R X Z = X.trace.re - 2 * (X*E).trace.re := by
    have g : meanPair R X Z = meanPair R X R - 2 * meanPair R X Y := by
      simp only [Z,meanPair,Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,
        trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.ofReal_re]
    rw [g,mean_pair_comm R X R,mean_pair_reference hr,h]
  rw [← gx]
  exact (mean_cauchy hr hx hz).trans (mul_le_mul_of_nonneg_right hzz (mean_pair_pos hr hx))

theorem mean_test_bound_zero (hr : R.PosDef) (hx : X.IsHermitian) (hz : X.trace = 0)
    (he : E.PosSemidef) (hf : ((1 : Sq I) - E).PosSemidef) :
    4 * (X*E).trace.re ^ 2 ≤ R.trace.re * meanPair R X X := by
  have g := mean_test_centered hr hx he hf
  rw [hz,Complex.zero_re,zero_sub,neg_sq,mul_pow] at g
  norm_num at g
  exact g

end QuantumCommon
