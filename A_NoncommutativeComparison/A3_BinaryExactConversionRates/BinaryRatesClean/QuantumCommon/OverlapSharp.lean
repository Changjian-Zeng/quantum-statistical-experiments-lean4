import QuantumCommon.SharpPair

/-! Sharpness of the factor two relating optimal common mass to the
classical overlap of the columns. The witnesses are faithful qubit states. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000

private def basisPair (x w : ℝ) : Sq Bit :=
  !![(w : ℂ), (x:ℂ) * w; 0, (w:ℂ)]

private theorem pair_data (x w : ℝ) (hw : w^2 * (x^2+2) = 1) :
    let V := basisPair x w
    let D := diagonal (fun i => (extremalD x i : ℂ))
    (V*Vᴴ).trace = 1 ∧ (V*D*Vᴴ).trace = 1 ∧
    (∑ i, colMass V i * min 1 (extremalD x i)) = 2*w^2 ∧
    (V*extremalM x*Vᴴ).trace.re = w^2*(4*x^2+1)/(x^2+2) := by
  have ht : 0 < x^2+1 := by positivity
  have hne : (x:ℂ)^2+1 ≠ 0 := by exact_mod_cast ht.ne'
  have hw' : (w:ℂ)^2 * ((x:ℂ)^2+2) = 1 := by exact_mod_cast hw
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hw', trace_fin_two]
    simp [Matrix.mul_apply,Fin.sum_univ_two,basisPair]
    ring
  · rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    simp [basisPair, Fin.sum_univ_two, extremalD]
    apply Eq.trans _ hw'
    field_simp
    ring
  · have h₀ : min 1 (extremalD x 0) = 1 :=
      min_eq_left (by simp [extremalD, sq_nonneg])
    have h₁ : min 1 (extremalD x 1) = 1/(x^2+1) :=
      min_eq_right (by change 1/(x^2+1) ≤ 1; rw [div_le_iff₀ ht]; nlinarith)
    rw [Fin.sum_univ_two, h₀, h₁]
    simp [colMass, Matrix.mul_apply, Fin.sum_univ_two, basisPair,Complex.mul_re,Complex.mul_im]
    field_simp
    ring
  · have htr : (basisPair x w * extremalM x * (basisPair x w)ᴴ).trace =
        ((w^2*(4*x^2+1)/(x^2+2) : ℝ) : ℂ) := by
      rw [trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [basisPair, extremalM, sharpRealPair]
      ring
    rw [htr, Complex.ofReal_re]

theorem overlap_sharp (c : ℝ) (hc : c < 2) :
    ∃ (A B V : Sq Bit) (d : Bit → ℝ), A.PosDef ∧ A.trace = 1 ∧
      B.PosDef ∧ B.trace = 1 ∧ IsUnit V ∧ (∀ i, 0 < d i) ∧
      A = V*Vᴴ ∧ B = V*diagonal (fun i => (d i : ℂ))*Vᴴ ∧
      c*(∑ i, colMass V i * min 1 (d i)) < sSup (commonTraces A B) := by
  let x := Real.sqrt (7/(2-c))
  have hpc : 0 < 2-c := sub_pos.mpr hc
  have hx : 0 < x := by unfold x; positivity
  have he : x^2 * (2-c) = 7 := by
    rw [show x = Real.sqrt (7/(2-c)) from rfl, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hpc.ne']
  let w := Real.sqrt (1/(x^2+2))
  have hw : w^2 * (x^2+2) = 1 := by
    rw [show w = Real.sqrt (1/(x^2+2)) from rfl, Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  have hw' : 0 < w := by unfold w; positivity
  let V := basisPair x w
  let D := diagonal (fun i => (extremalD x i : ℂ))
  have hv : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    simp [V,basisPair,hw'.ne']
  have hd : ∀ i, 0 < extremalD x i := by
    intro i
    fin_cases i <;> simp [extremalD] <;> positivity
  have hp : D.PosDef := PosDef.diagonal (fun i => Complex.real_lt_real.mpr (hd i))
  have ha : (V*Vᴴ).PosDef := by
    simpa [Matrix.star_eq_conjTranspose] using hv.posDef_star_right_conjugate_iff.mpr
      (PosDef.one : (1:Sq Bit).PosDef)
  have hb : (V*D*Vᴴ).PosDef := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hv.posDef_star_right_conjugate_iff.mpr hp
  obtain ⟨hta, htb, heq, htr⟩ := pair_data x w hw
  refine ⟨V*Vᴴ, V*D*Vᴴ, V, extremalD x, ha, hta, hb, htb, hv, hd, rfl, rfl, ?_⟩
  have hm : (V*extremalM x*Vᴴ).trace.re ∈ commonTraces (V*Vᴴ) (V*D*Vᴴ) := by
    obtain ⟨h₀,h₁,h₂⟩ := extremalM_common hx
    refine ⟨_, h₀.mul_mul_conjTranspose_same V, ?_, ?_, rfl⟩
    · simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using
        h₁.mul_mul_conjTranspose_same V
    · simpa only [Matrix.mul_sub, Matrix.sub_mul] using h₂.mul_mul_conjTranspose_same V
  have hu : BddAbove (commonTraces (V*Vᴴ) (V*D*Vᴴ)) := by
    refine ⟨2 * (((V*Vᴴ)⁻¹+(V*D*Vᴴ)⁻¹)⁻¹).trace.re, ?_⟩
    rintro _ ⟨Z,hz,h₁,h₂,rfl⟩
    exact parallel_trace_upper ha hb hz h₁ h₂
  apply lt_of_lt_of_le _ (le_csSup hu hm)
  unfold V
  rw [heq,htr, lt_div_iff₀ (by positivity)]
  have h : c*2*(x^2+2) < 4*x^2+1 := by linarith only [he,hc]
  linarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos hw')]

end QuantumCommon
