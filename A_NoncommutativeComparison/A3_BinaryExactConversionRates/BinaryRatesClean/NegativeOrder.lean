import AcrossSum

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge JointGrid JointLift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D] {s : ℝ}

theorem negative_mono (hs : s < 0) {X Y : Sq D} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : X ≤ Y) : gauge s X ≤ gauge s Y := by
  have hu : s < 1 := hs.trans zero_lt_one
  obtain ⟨P,v,p,t,hv,e⟩ := unit_spectrum hy
  have step (i : D) : (P i * massPower X ((1-s)⁻¹)).trace.re ≤ v i ^ ((1-s)⁻¹) := by
    have hp := atAngle_proj_pos (p.herm i) (p.idem i)
    have bound : (P i * X).trace.re ≤ (P i * Y).trace.re := by
      have b := altTrace_nonneg hp (Matrix.le_iff.mp h)
      rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at b
    have eig : P i * Y = v i • P i := by
      rw [← e, binEval, Matrix.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, p.idem]
      · intro j _ ne
        rw [Matrix.mul_smul, p.orth i j ne.symm, smul_zero]
      · simp
    rw [eig, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, t, mul_one, zero_mul, sub_zero] at bound
    exact ((trace_average hp (t i) hx hu).2 hs).trans
      (rpow_le_rpow (altTrace_nonneg hp hx) bound (inv_nonneg.mpr (sub_pos.mpr hu).le))
  have cmp : powSum s X ≤ powSum s Y := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, p.total, Matrix.one_mul] at z
    rw [powSum, powSum, ← e, mass_eval p hv, eval_unit_trace t]
    exact z
  exact ((signed_gauge_iff hy hx hu).mpr ⟨fun h => (hs.not_ge h.le).elim, fun _ => cmp⟩).2 hs

theorem gauge_gram (hu : s < 1) (A : Sq D) : gauge s (A * Aᴴ) = gauge s (Aᴴ * A) := by
  have a := Matrix.posSemidef_self_mul_conjTranspose A
  have b := Matrix.posSemidef_conjTranspose_mul_self A
  have e : Aᴴ * (A * Aᴴ) = (Aᴴ * A) * Aᴴ := (Matrix.mul_assoc _ _ _).symm
  have p := inv_pos.mpr (sub_pos.mpr hu)
  rw [JointGrid.gauge, JointGrid.gauge, ← mass_step_pos a p, Matrix.mul_assoc, mass_intertwine a b e,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, mass_step_pos b p]

theorem gram_order (hs : s < 0) {A B : Sq D} (h : Aᴴ * A ≤ Bᴴ * B) :
    gauge s (A * Aᴴ) ≤ gauge s (B * Bᴴ) := by
  have hu : s < 1 := hs.trans zero_lt_one
  rw [gauge_gram hu A, gauge_gram hu B]
  exact negative_mono hs (posSemidef_conjTranspose_mul_self A)
    (posSemidef_conjTranspose_mul_self B) h

theorem gauge_sandwich (hs : s < 0) {H K : Sq D} {c : ℝ}
    (hh : H.PosSemidef) (hc : 0 ≤ c) (hk : Kᴴ * K ≤ c • (1 : Sq D)) :
    gauge s (K * H * Kᴴ) ≤ c * gauge s H := by
  have hu : s < 1 := hs.trans zero_lt_one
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
  exact negative_mono hs (posSemidef_conjTranspose_mul_self _) (hh.smul hc) cmp

theorem amp_dominate (K : Sq D) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I],
      ((1:Sq I) ⊗ₖ K)ᴴ * ((1:Sq I) ⊗ₖ K) ≤ c • (1:Sq (I × D)) := by
  have p := Matrix.posSemidef_conjTranspose_mul_self K
  let c := (Kᴴ*K).trace.re
  have hc : 0 ≤ c := (Complex.nonneg_iff.mp p.trace_nonneg).1
  have le : Kᴴ * K ≤ c • (1 : Sq D) := by
    simpa only [Complex.coe_smul] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one p)
  have a : (((c+1) : ℝ) • (1 : Sq D) - Kᴴ*K).PosSemidef := by
    rw [add_smul, one_smul, add_sub_right_comm]
    exact (Matrix.le_iff.mp le).add Matrix.PosSemidef.one
  refine ⟨c+1, by positivity, ?_⟩
  intro I _ _
  have b := (show (1:Sq I).PosSemidef from Matrix.PosSemidef.one).kronecker a
  have k (A B : Sq D) : (1:Sq I) ⊗ₖ (A-B) = (1:Sq I) ⊗ₖ A - (1:Sq I) ⊗ₖ B := by
    ext ⟨i,j⟩ ⟨u,v⟩ : 1
    simp only [kronecker_apply, Matrix.sub_apply, mul_sub]
  rw [k, kronecker_smul, one_kronecker_one] at b
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  exact Matrix.le_iff.mpr b

theorem negative_identity {s : ℝ} (hs : s < 0) {X Y : Sq D} (_hx : X.PosDef) (hy : Y.PosDef) :
    ∃ t : ℝ, Full (CPTPMap.id D) X Y s t := by
  let K : Sq D := X * ↑(hy.isUnit.unit⁻¹)
  have e : K * Y = X := by
    dsimp only [K]
    rw [Matrix.mul_assoc, show (↑(hy.isUnit.unit⁻¹) : Sq D) * Y = 1 from hy.isUnit.unit.inv_mul,
      Matrix.mul_one]
  obtain ⟨c,hc,k⟩ := amp_dominate K
  refine ⟨log c / (-s), ?_⟩
  intro I _ _ T ht
  refine ⟨fun h => (hs.not_ge h.le).elim, fun _ => ?_⟩
  rw [amp_id, mul_div_cancel₀ _ (neg_pos.mpr hs).ne', exp_log hc]
  let A := (1:Sq I) ⊗ₖ K
  let B := (1:Sq I) ⊗ₖ Y
  have h := gauge_sandwich hs (ht.mul_mul_conjTranspose_same B) hc.le (k I)
  have f : A * B = (1:Sq I) ⊗ₖ X := by
    rw [← mul_kronecker_mul, Matrix.one_mul, e]
  rw [← f, conjTranspose_mul]
  simpa only [A, B, Matrix.mul_assoc] using h

end SingleSign

#print axioms SingleSign.negative_mono
#print axioms SingleSign.gauge_gram
#print axioms SingleSign.gram_order
#print axioms SingleSign.gauge_sandwich
#print axioms SingleSign.amp_dominate
#print axioms SingleSign.negative_identity
