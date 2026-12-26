import QuantumCommon.ArcScores

/-! Products and monotone changes of the constant matrices in polynomial
bands. The two factors need the same point of the circle. -/
namespace QuantumCommon
open QCert Matrix Filter Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 650000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {L M : Sq I} {U V : Sq J} {f : ℂ → Sq I} {g : ℂ → Sq J}

private theorem arcSlack_band_psd (ha : ArcBand f L M) {z : ℂ} (hz : ‖z‖ = 1) :
    (f z).PosSemidef := by
  obtain ⟨hl,_,P,_,_,_,h⟩ := ha
  simpa only [sub_add_cancel] using
    (h z hz).1.add (hl.conjTranspose_mul_mul_same (indexDegree_evalMat P z))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem arcSlack_eval_product (P : I → I → Polynomial ℂ) (Q : J → J → Polynomial ℂ)
    (z : ℂ) :
    indexDegree_evalMat (fun i j : I × J => P i.1 j.1 * Q i.2 j.2) z =
      indexDegree_evalMat P z ⊗ₖ indexDegree_evalMat Q z := by
  ext i j : 1
  simp [indexDegree_evalMat,kroneckerMap_apply]

theorem arcSlack_band_product (ha : ArcBand f L M) (hb : ArcBand g U V) :
    ArcBand (fun z => f z ⊗ₖ g z) (L ⊗ₖ U) (M ⊗ₖ V) := by
  have hf := fun {z : ℂ} (hz : ‖z‖ = 1) => arcSlack_band_psd ha hz
  have hg := fun {z : ℂ} (hz : ‖z‖ = 1) => arcSlack_band_psd hb hz
  obtain ⟨hl,hm,P,Q,hp,hq,h⟩ := ha
  obtain ⟨hu,hv,A,B,ha,hb,k⟩ := hb
  refine ⟨hl.kronecker hu,hm.kronecker hv,
    fun i j => P i.1 j.1 * A i.2 j.2,fun i j => Q i.1 j.1 * B i.2 j.2,?_,?_,?_⟩
  · rw [arcSlack_eval_product,hp,ha,one_kronecker_one]
  · rw [arcSlack_eval_product,hq,hb,one_kronecker_one]
  intro z hz
  simp only [arcSlack_eval_product,conjTranspose_kronecker,← mul_kronecker_mul]
  exact ⟨indexOrder_kron_mono (hl.conjTranspose_mul_mul_same _) (hu.conjTranspose_mul_mul_same _)
      (h z hz).1 (k z hz).1,
    indexOrder_kron_mono ((hf hz).conjTranspose_mul_mul_same _)
      ((hg hz).conjTranspose_mul_mul_same _) (h z hz).2 (k z hz).2⟩

theorem arcSlack_band_mono {L' M' : Sq I} (ha : ArcBand f L M)
    (hl : L'.PosSemidef) (hu : (L-L').PosSemidef) (hv : (M'-M).PosSemidef) :
    ArcBand f L' M' := by
  obtain ⟨_,hm,P,Q,hp,hq,h⟩ := ha
  refine ⟨hl,by simpa only [sub_add_cancel] using hv.add hm,P,Q,hp,hq,fun z hz => ?_⟩
  have g := hu.conjTranspose_mul_mul_same (indexDegree_evalMat P z)
  rw [Matrix.mul_sub,Matrix.sub_mul] at g
  exact ⟨by simpa only [sub_add_sub_cancel] using (h z hz).1.add g,
    by simpa only [sub_add_sub_cancel] using hv.add (h z hz).2⟩

omit [DecidableEq I] in
private theorem arcSlack_band_target {M : Sq I} {x : ℝ} (hm : 0 < M.trace.re) :
    (((x/M.trace.re:ℝ):ℂ) • M).trace.re = x := by
  rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul,div_mul_cancel₀ _ hm.ne']

theorem arcSlack_band_adjust (ha : ArcBand f L M) {x y : ℝ}
    (hx : 0 < x) (hl : x ≤ L.trace.re) (hm : 0 < M.trace.re) (hy : M.trace.re ≤ y) :
    ∃ L' M' : Sq I, ArcBand f L' M' ∧ L'.trace.re = x ∧ M'.trace.re = y := by
  have hp := hx.trans_le hl
  have hr : 0 ≤ x/L.trace.re := (div_pos hx hp).le
  have hu : 0 ≤ 1 - x/L.trace.re := sub_nonneg.mpr ((div_le_one hp).mpr hl)
  have hv : 0 ≤ y/M.trace.re - 1 := sub_nonneg.mpr ((one_le_div hm).mpr hy)
  refine ⟨_,_,arcSlack_band_mono ha
    (ha.1.smul (show (0:ℂ) ≤ ((x/L.trace.re:ℝ):ℂ) by exact_mod_cast hr)) ?_ ?_,
    arcSlack_band_target hp,arcSlack_band_target hm⟩
  · simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] using
      ha.1.smul (show (0:ℂ) ≤ ((1 - x/L.trace.re:ℝ):ℂ) by exact_mod_cast hu)
  · simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul] using
      ha.2.1.smul (show (0:ℂ) ≤ ((y/M.trace.re - 1:ℝ):ℂ) by exact_mod_cast hv)

end QuantumCommon
