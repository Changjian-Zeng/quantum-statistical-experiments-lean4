import UseExchange

/-! Projecting a channel on both sides gives a completely positive map
with a controlled image of the identity. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P M X : Sq I} {Q N Y : Sq J} {t d c : ℝ}

def arcSlackClip (T : CPTPMap I J) (P : Sq I) (Q : Sq J) : CPMap I J where
  krausLen := T.krausLen
  kraus k := Q * T.kraus k * P

theorem arcSlackClip_apply (T : CPTPMap I J) (P : Sq I) (Q : Sq J) (Z : Sq I)
    (hp : P.IsHermitian) (hq : Q.IsHermitian) :
    (arcSlackClip T P Q).apply Z = Q * T.apply (P*Z*P) * Q := by
  simp only [arcSlackClip,CPMap.apply,CPTPMap.apply,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,hp.eq,hq.eq,Matrix.mul_assoc]
  rfl

theorem arcSlackClip_commute (hp : P.IsHermitian) (he : P*P=P)
    (hx : X.PosSemidef) (hc : Commute P X) : (X-P*X*P).PosSemidef := by
  have h : P*X*P = P*X := by rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,he]
  have v := hx.conjTranspose_mul_mul_same (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,h,← hc.eq,sub_self,sub_zero] at v
  rwa [h]

theorem arcSlackClip_row (T : CPTPMap I J) (hp : P.IsHermitian) (he : P*P=P)
    (hq : Q.IsHermitian) (hg : Q*Q=Q) (hx : X.PosSemidef)
    (hc : Commute P X) (hk : Commute Q Y) (ht : T.apply X = Y) :
    (Y - (arcSlackClip T P Q).apply X).PosSemidef := by
  have hy := ht ▸ T.apply_posSemidef hx
  have hu := arcSlackClip_commute hq hg hy hk
  have hv := (T.apply_posSemidef (arcSlackClip_commute hp he hx hc)).conjTranspose_mul_mul_same Q
  rw [hq.eq,T.apply_sub,ht,Matrix.mul_sub,Matrix.sub_mul] at hv
  rw [arcSlackClip_apply T _ _ _ hp hq]
  simpa only [sub_add_sub_cancel] using hu.add hv

theorem arcSlackClip_one (T : CPTPMap I J) (hp : P.IsHermitian) (he : P*P=P)
    (hq : Q.IsHermitian) (hg : Q*Q=Q) (ht : 0 ≤ t) (hd : t ≤ d)
    (hs : (Q * ((t:ℂ) • (1 : Sq J) - T.apply P) * Q).PosSemidef) :
    ((d:ℂ) • (1 : Sq J) - (arcSlackClip T P Q).apply 1).PosSemidef := by
  have hv : ((1 : Sq J) - Q).PosSemidef := by
    have h := arcSlackClip_commute hq hg PosSemidef.one (Commute.one_right _)
    rwa [Matrix.mul_one,hg] at h
  have hu := hv.smul (show (0:ℂ) ≤ (t:ℂ) by exact_mod_cast ht)
  have hw := (PosSemidef.one : (1 : Sq J).PosSemidef).smul
    (show (0:ℂ) ≤ (d:ℂ) - (t:ℂ) by exact_mod_cast sub_nonneg.mpr hd)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hg] at hs
  rw [smul_sub] at hu
  rw [sub_smul] at hw
  rw [arcSlackClip_apply T _ _ _ hp hq,Matrix.mul_one,he]
  simpa only [sub_add_sub_cancel] using (hw.add hu).add hs

theorem arcSlackClip_trace (T : CPTPMap I J) (hp : P.IsHermitian)
    (hq : Q.IsHermitian) (hg : Q*Q=Q)
    (h : ((c:ℂ) • N - (arcSlackClip T P Q).apply M).PosSemidef) :
    (Q * T.apply (P*M*P)).trace.re ≤ c * (Q*N).trace.re := by
  have he := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same Q).trace_nonneg).1
  rw [hq.eq,trace_mul_cycle,hg,Matrix.mul_sub,Matrix.mul_smul,
    arcSlackClip_apply T _ _ _ hp hq,← Matrix.mul_assoc,← Matrix.mul_assoc,hg,
    trace_sub,trace_smul,smul_eq_mul,trace_mul_cycle,hg,Complex.sub_re,Complex.re_ofReal_mul] at he
  exact sub_nonneg.mp he

end QuantumCommon
