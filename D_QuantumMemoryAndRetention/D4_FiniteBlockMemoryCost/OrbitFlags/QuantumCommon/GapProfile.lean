import QuantumCommon.MeanTrace
import QuantumCommon.MeanFrame
import QuantumCommon.Laws

/-! Profiles on word spaces with one additional tensor factor. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P Q M : Matrix I I ℂ} {R S : Matrix J J ℂ} {s : ℝ}

private theorem gap_field_power (V : Sq I) (a : I → ℝ) (n : ℕ) :
    tensorPowerMat (pairField V a) n = pairField (tensorPowerMat V n) (law a n) := by
  rw [pairField, pairField, ← tensorPowerMat_mul, ← tensorPowerMat_mul, law_diag,
    tensorPowerMat_conjTranspose]

omit [Fintype I] [DecidableEq I] in
private theorem gap_edge_power {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (s : ℝ) (n : ℕ) (w : Fin n → I) :
    law (fun i => edgeSeg (a i) (b i) s) n w = edgeSeg (law a n w) (law b n w) s := by
  unfold law
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [edgeSeg]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih]
    exact edge_seg_mul (ha _) (hb _) (Finset.prod_nonneg fun _ _ => ha _)
      (Finset.prod_nonneg fun _ _ => hb _) s

/-- The word-indexed tensor power preserves the full matrix witness, including
the empty word and all coordinates where one of the rows vanishes. -/
theorem gap_mean_power (h : HasMean P Q s M) (n : ℕ) :
    HasMean (tensorPowerMat P n) (tensorPowerMat Q n) s (tensorPowerMat M n) := by
  obtain ⟨V, a, b, hv, ha, hb, rfl, rfl, rfl⟩ := h
  have h1 := Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det _).mp hv)
  have h2 := Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det _).mp hv)
  have ht : IsUnit (tensorPowerMat V n) :=
    ⟨⟨tensorPowerMat V n, tensorPowerMat V⁻¹ n, by rw [tensorPowerMat_mul, h1, tensorPowerMat_one],
      by rw [tensorPowerMat_mul, h2, tensorPowerMat_one]⟩, rfl⟩
  refine ⟨_, _, _, ht, law_nonneg a n ha, law_nonneg b n hb, gap_field_power V a n,
    gap_field_power V b n, ?_⟩
  rw [operatorPath, operatorPath, gap_field_power, funext (gap_edge_power ha hb s n)]

private theorem gap_mean_trace (h : HasMean P Q s M) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    M.trace = (commonProfile P Q s : ℂ) := by
  rw [← hasMean_trace h hs]
  obtain ⟨V, a, b, _, _, _, _, _, rfl⟩ := h
  exact Complex.ext rfl (posSemidef_trace_im_zero (operatorPath_psd V a b s))

/-- A common tilt gives a product identity without any trace normalization. -/
theorem gap_profile_power_aux_psd (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hu : S.PosSemidef) (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (tensorPowerMat P n ⊗ₖ R) (tensorPowerMat Q n ⊗ₖ S) s =
      commonProfile P Q s ^ n * commonProfile R S s := by
  obtain ⟨M, hm⟩ := hasMean_exists hp hq s
  obtain ⟨N, hn⟩ := hasMean_exists hr hu s
  apply Complex.ofReal_injective
  rw [← gap_mean_trace (hasMean_tensor (gap_mean_power hm n) hn) hs, trace_kronecker,
    tensorPowerMat_trace, gap_mean_trace hm hs, gap_mean_trace hn hs,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem gap_profile_power_aux (hp : P.PosDef) (hq : Q.PosDef)
    (hr : R.PosDef) (hu : S.PosDef) (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (tensorPowerMat P n ⊗ₖ R) (tensorPowerMat Q n ⊗ₖ S) s =
      commonProfile P Q s ^ n * commonProfile R S s :=
  gap_profile_power_aux_psd hp.posSemidef hq.posSemidef hr.posSemidef hu.posSemidef n hs

/-- On a nonzero space every tilt of a faithful pair has positive profile. -/
theorem gap_profile_pos [Nonempty I] (hp : P.PosDef) (hq : Q.PosDef)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < commonProfile P Q s := by
  obtain ⟨V, a, b, hv, ha, hb, ea, eb⟩ := exists_psd_pair hp.posSemidef hq.posSemidef
  have hp' : (realDiag a).PosDef := hv.posDef_star_right_conjugate_iff.mp (ea ▸ hp)
  have hq' : (realDiag b).PosDef := hv.posDef_star_right_conjugate_iff.mp (eb ▸ hq)
  rw [profile_eq hv ha hb ea eb hs, pressure]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have h₁ : 0 < a i := by
    simpa only [realDiag, diagonal_apply_eq, Complex.ofReal_re] using
      (Complex.pos_iff.mp (hp'.diag_pos (i := i))).1
  have h₂ : 0 < b i := by
    simpa only [realDiag, diagonal_apply_eq, Complex.ofReal_re] using
      (Complex.pos_iff.mp (hq'.diag_pos (i := i))).1
  rw [sharedWeight, ite_eq_left ⟨h₁, h₂⟩]
  exact mul_pos (mul_pos (colMass_pos hv i) h₁) (Real.exp_pos _)

end QuantumCommon
