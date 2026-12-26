import ShiftBound

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge JointGrid JointLift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D] {s : ℝ}

theorem positive_mono (hs : 0 < s) (hu : s < 1) {X Y : Sq D} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : X ≤ Y) : gauge s X ≤ gauge s Y := by
  obtain ⟨P,v,p,t,hv,e⟩ := unit_spectrum hx
  have step (i : D) : v i ^ ((1-s)⁻¹) ≤ (P i * massPower Y ((1-s)⁻¹)).trace.re := by
    have hp := atAngle_proj_pos (p.herm i) (p.idem i)
    have bound : (P i * X).trace.re ≤ (P i * Y).trace.re := by
      have b := altTrace_nonneg hp (Matrix.le_iff.mp h)
      rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at b
    have eig : P i * X = v i • P i := by
      rw [← e, binEval, Matrix.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, p.idem]
      · intro j _ ne
        rw [Matrix.mul_smul, p.orth i j ne.symm, smul_zero]
      · simp
    rw [eig, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, t, mul_one, zero_mul, sub_zero] at bound
    exact (rpow_le_rpow (hv i) bound (inv_nonneg.mpr (sub_pos.mpr hu).le)).trans
      ((trace_average hp (t i) hy hu).1 hs)
  have cmp : powSum s X ≤ powSum s Y := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, p.total, Matrix.one_mul] at z
    rw [powSum, powSum, ← e, mass_eval p hv, eval_unit_trace t]
    exact z
  exact ((signed_gauge_iff hx hy hu).mpr ⟨fun _ => cmp, fun h => (hs.not_ge h.le).elim⟩).1 hs

theorem positive_sandwich (hs : 0 < s) (hu : s < 1) {H K : Sq D} {c : ℝ}
    (hh : H.PosSemidef) (hc : 0 ≤ c) (hk : Kᴴ * K ≤ c • (1 : Sq D)) :
    gauge s (K * H * Kᴴ) ≤ c * gauge s H := by
  let L := CFC.sqrt H
  have hl : Lᴴ = L := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).1
  have e : L * L = H := CFC.sqrt_mul_sqrt_self H hh.nonneg
  have h := (Matrix.le_iff.mp hk).conjTranspose_mul_mul_same L
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hl, e] at h
  have cmp : (K*L)ᴴ * (K*L) ≤ c • H := by
    rw [conjTranspose_mul, hl, ← Matrix.mul_assoc, Matrix.mul_assoc L Kᴴ K]
    exact Matrix.le_iff.mpr h
  have u : (K*L) * (K*L)ᴴ = K * H * Kᴴ := by
    rw [conjTranspose_mul, hl, ← Matrix.mul_assoc, Matrix.mul_assoc K L L, e]
  rw [← u, gauge_gram hu, ← gauge_scale hc hh hu]
  exact positive_mono hs hu (posSemidef_conjTranspose_mul_self _) (hh.smul hc) cmp

theorem positive_identity (hs : 0 < s) (hu : s < 1) {X Y : Sq D} (hx : X.PosDef) (_hy : Y.PosDef) :
    ∃ t : ℝ, Full (CPTPMap.id D) X Y s t := by
  let K : Sq D := Y * ↑(hx.isUnit.unit⁻¹)
  have e : K * X = Y := by
    dsimp only [K]
    rw [Matrix.mul_assoc, show (↑(hx.isUnit.unit⁻¹) : Sq D) * X = 1 from hx.isUnit.unit.inv_mul,
      Matrix.mul_one]
  obtain ⟨c,hc,k⟩ := amp_dominate K
  refine ⟨log c / s, ?_⟩
  intro I _ _ T ht
  refine ⟨fun _ => ?_, fun h => (hs.not_ge h.le).elim⟩
  rw [amp_id, neg_mul, mul_div_cancel₀ _ hs.ne', exp_neg, exp_log hc, inv_mul_le_iff₀ hc]
  let A := (1:Sq I) ⊗ₖ K
  let B := (1:Sq I) ⊗ₖ X
  have h := positive_sandwich hs hu (ht.mul_mul_conjTranspose_same B) hc.le (k I)
  have f : A * B = (1:Sq I) ⊗ₖ Y := by
    rw [← mul_kronecker_mul, Matrix.one_mul, e]
  rw [← f, conjTranspose_mul]
  simpa only [A, B, Matrix.mul_assoc] using h

variable {O : Type} [Fintype O] [DecidableEq O]

theorem positive_bound (Φ : CPTPMap D O) {s : ℝ} (hs : 0 < s) (hu : s < 1)
    {X : Sq D} {Y : Sq O} (hx : X.PosDef) (hy : Y.PosDef) :
    ∃ t : ℝ, Full Φ X Y s t := by
  obtain ⟨r,hr⟩ := positive_identity hs hu hx Matrix.PosDef.one
  obtain ⟨q,hq⟩ := channel_bound Φ (by linarith) hu hs.ne'
  obtain ⟨u,hv⟩ := positive_identity hs hu Matrix.PosDef.one hy
  have h := (hr.trans hq).trans hv
  refine ⟨r + q + u, ?_⟩
  intro I _ _
  apply (h I).congr
  intro T
  rw [amp_comp, amp_id, amp_comp, amp_id]

end SingleSign

#print axioms SingleSign.positive_mono
#print axioms SingleSign.positive_sandwich
#print axioms SingleSign.positive_identity
#print axioms SingleSign.positive_bound
