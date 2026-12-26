import QuantumCommon.MeanTrace
import QuantumCommon.GapSpectrum
import QuantumCommon.GapNormalize

/-! A single basis of normalized directions for the entire operator path. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {E : Type} [Fintype E] [DecidableEq E] {P Q : Matrix E E ℂ}

private theorem source_field (V : Matrix E E ℂ) (w : E → ℝ) :
    pairField V w = ∑ i, (w i : ℂ) • vecProj (Vᵀ i) := by
  ext i j
  unfold pairField
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
    transpose_apply, Matrix.mul_diagonal, conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- One invertible synthesis matrix works for both endpoints and all
intermediate parameters. No orthogonality of its columns is assumed. -/
theorem gap_source_basis (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ (V : Matrix E E ℂ) (w z : E → ℝ), IsUnit V ∧
      (∀ i, ∑ t, ‖V t i‖ ^ 2 = 1) ∧ (∀ i, 0 < w i) ∧
      P = ∑ i, (w i : ℂ) • vecProj (Vᵀ i) ∧
      Q = ∑ i, ((w i * Real.exp (z i) : ℝ) : ℂ) • vecProj (Vᵀ i) ∧
      ∀ s : ℝ, HasMean P Q s
        (∑ i, ((w i * Real.exp (s * z i) : ℝ) : ℂ) • vecProj (Vᵀ i)) := by
  obtain ⟨U,a,hu,ha,hP,hQ⟩ := gap_spectrum hp hq
  obtain ⟨V,L,w,z,hl,hv,hw,_,h0,h1⟩ :=
    gap_normalize (Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det _).mp hu)) ha
  have hunit : IsUnit V := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have h := congrArg Matrix.det hl
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr (fun hz => by rw [hz, mul_zero] at h; exact zero_ne_one h)
  have hp' := hP.trans h0
  have hq' := hQ.trans h1
  refine ⟨V,w,z,hunit,hv,hw,hp',hq',fun s => ?_⟩
  let u := fun i => w i * Real.exp (z i)
  have hpos (i) : 0 < u i := mul_pos (hw i) (Real.exp_pos _)
  refine ⟨V,w,u,hunit,fun i => (hw i).le,fun i => (hpos i).le,
    hp'.trans (source_field V w).symm,hq'.trans (source_field V u).symm,?_⟩
  rw [operatorPath,source_field]
  apply Finset.sum_congr rfl
  intro i _
  have he : u i / w i = Real.exp (z i) := mul_div_cancel_left₀ _ (hw i).ne'
  rw [edgeSeg, ite_eq_left ⟨hw i,hpos i⟩, he, Real.log_exp]

/-- The weights of the normalized directions give the exact operational
profile at every parameter in the closed unit interval. -/
theorem gap_source (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ (v : E → E → ℂ) (w z : E → ℝ), (∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) ∧
      (∀ i, 0 < w i) ∧ P = ∑ i, (w i : ℂ) • vecProj (v i) ∧
      Q = ∑ i, ((w i * Real.exp (z i) : ℝ) : ℂ) • vecProj (v i) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∑ i, w i * Real.exp (s * z i) = commonProfile P Q s := by
  obtain ⟨V,w,z,_,hv,hw,hp',hq',hm⟩ := gap_source_basis hp hq
  refine ⟨fun i => Vᵀ i,w,z,hv,hw,hp',hq',fun s hs => ?_⟩
  have htr (i) : (vecProj (Vᵀ i)).trace = 1 := (vecProj_isQuantumState (v := Vᵀ i) (hv i)).2
  simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, htr, mul_one,
    ← Complex.ofReal_sum, Complex.ofReal_re] using hasMean_trace (hm s) hs

end QuantumCommon
