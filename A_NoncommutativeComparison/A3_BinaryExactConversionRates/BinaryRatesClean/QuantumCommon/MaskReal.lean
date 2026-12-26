import QuantumCommon.MaskRealBase
import QuantumCommon.EdgeRegionScalar

/-! One diagonal tensor factor acts by a weighted sum of real shifts.
A letter absent in either law contributes zero, even at endpoint orders. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 850000

private theorem real_weights {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s t : ℝ) :
    0 < edgeSeg p q s ∧
    edgeSeg p q s * exp (s * (t + log (p/q))) = exp (s*t) * p ∧
    edgeSeg p q s * exp ((s-1) * (t + log (p/q))) = exp ((s-1)*t) * q := by
  rw [edgeSeg,ite_eq_left ⟨hp,hq⟩]
  refine ⟨mul_pos hp (exp_pos _),?_,?_⟩
  · rw [mul_assoc,← exp_add,log_div hp.ne' hq.ne',log_div hq.ne' hp.ne',
      show s * (log q - log p) + s * (t + (log p - log q)) = s*t by ring,mul_comm]
  · rw [mul_assoc,← exp_add,log_div hp.ne' hq.ne',log_div hq.ne' hp.ne',
      show s * (log q - log p) + (s-1) * (t + (log p - log q)) =
        (s-1)*t + (log q - log p) by ring,← log_div hq.ne' hp.ne',
      exp_add, exp_log (div_pos hq hp),mul_left_comm,mul_div_cancel₀ _ hp.ne']

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {K L Z : Sq J}

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem real_diagonal_piece (p : I → ℝ) (t : ℝ) (i : I)
    {W : Sq (I × J)}
    (h : (tiltRow (diagonal (fun k => (p k:ℂ)) ⊗ₖ K) t - W).PosSemidef) :
    ((((exp t * p i : ℝ):ℂ) • K) - W.submatrix (Prod.mk i) (Prod.mk i)).PosSemidef := by
  have he : (tiltRow (diagonal (fun k => (p k:ℂ)) ⊗ₖ K) t - W).submatrix (Prod.mk i) (Prod.mk i)
      = (((exp t * p i : ℝ):ℂ) • K) - W.submatrix (Prod.mk i) (Prod.mk i) := by
    ext a b
    simp [tiltRow,kroneckerMap_apply,mul_assoc]
  exact he ▸ h.submatrix (Prod.mk i)

omit [Fintype J] [DecidableEq J] in
private theorem real_rescale {c r : ℝ} (hc : 0 < c) {t : ℝ} (he : c * exp t = r)
    (h : ((r:ℂ) • K - Z).PosSemidef) :
    (tiltRow K t - ((c⁻¹:ℝ):ℂ) • Z).PosSemidef := by
  have hh := h.smul (show (0:ℂ) ≤ ((c⁻¹:ℝ):ℂ) by exact_mod_cast (inv_pos.mpr hc).le)
  rwa [smul_sub,smul_smul,← Complex.ofReal_mul,← he,inv_mul_cancel_left₀ hc.ne'] at hh

omit [DecidableEq J] in
private theorem real_piece_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s t : ℝ)
    (hz : Z.PosSemidef) (ha : ((((exp (s*t)*p:ℝ):ℂ) • K) - Z).PosSemidef)
    (hb : ((((exp ((s-1)*t)*q:ℝ):ℂ) • L) - Z).PosSemidef) :
    Z.trace.re ≤ edgeSeg p q s * realMass K L s (t + log (p/q)) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h] at ha ⊢
    have ht := (Complex.nonneg_iff.mp ha.trace_nonneg).1
    simpa [edgeSeg] using ht
  rcases hq.eq_or_lt with g | g
  · rw [← g] at hb ⊢
    have ht := (Complex.nonneg_iff.mp hb.trace_nonneg).1
    simpa [edgeSeg] using ht
  obtain ⟨hc,he,hf⟩ := real_weights h g s t
  apply (inv_mul_le_iff₀ hc).mp
  apply le_csSup ⟨_,subtrace_le⟩
  refine ⟨_,hz.smul (show (0:ℂ) ≤ (((edgeSeg p q s)⁻¹:ℝ):ℂ) by
    exact_mod_cast (inv_pos.mpr hc).le),real_rescale hc he ha,real_rescale hc hf hb,?_⟩
  rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq J] in
theorem real_step_nn (hk : K.PosSemidef) (hl : L.PosSemidef) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s t : ℝ) :
    realMass (diagonal (fun i => (p i:ℂ)) ⊗ₖ K) (diagonal (fun i => (q i:ℂ)) ⊗ₖ L) s t ≤
      ∑ i, edgeSeg (p i) (q i) s * realMass K L s (t + Real.log (p i / q i)) := by
  have hP : (diagonal (fun i => (p i:ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨hp i,rfl⟩
  have hQ : (diagonal (fun i => (q i:ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨hq i,rfl⟩
  refine csSup_le ⟨0, common_has_zero (tiltRow_psd (hP.kronecker hk) _)
    (tiltRow_psd (hQ.kronecker hl) _)⟩ ?_
  rintro _ ⟨W,hw,ha,hb,rfl⟩
  have ht : W.trace.re = ∑ i, (W.submatrix (Prod.mk i) (Prod.mk i)).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum,
      Matrix.submatrix_apply]
  rw [ht]
  exact Finset.sum_le_sum fun i _ => real_piece_le (hp i) (hq i) s t
    (hw.submatrix (Prod.mk i)) (real_diagonal_piece p _ i ha) (real_diagonal_piece q _ i hb)

omit [DecidableEq J] in
theorem real_step [DecidableEq J] (hk : K.PosSemidef) (hl : L.PosSemidef) (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (s t : ℝ) :
    realMass (diagonal (fun i => (p i:ℂ)) ⊗ₖ K) (diagonal (fun i => (q i:ℂ)) ⊗ₖ L) s t ≤
      ∑ i, edgeSeg (p i) (q i) s * realMass K L s (t + Real.log (p i / q i)) :=
  real_step_nn hk hl p q (fun i => (hp i).le) (fun i => (hq i).le) s t

end QuantumCommon