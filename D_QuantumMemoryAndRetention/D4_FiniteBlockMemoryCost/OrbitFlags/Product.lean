import GeneralTensor
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace QCert

variable {I J : Type}

/-- If Z lies below kA and B, then Z/k is a common lower bound of
    A and B. Applying the geometric mean bound needs no commutation. -/
theorem common_slack [Fintype J] [DecidableEq J] {A B C Z : Sq J} {k : ℝ}
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hz : Z.PosSemidef) (hza : ((k:ℂ) • A - Z).PosSemidef)
    (hzb : (B-Z).PosSemidef) (hk : 1 ≤ k) :
    (k • C - Z).PosSemidef := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have heq : k • A = (k:ℂ) • A := RCLike.real_smul_eq_coe_smul (K := ℂ) k A
  rw [← heq] at hza
  have hki := inv_nonneg.mpr hk0.le
  have h₁ := hza.smul hki
  rw [smul_sub, inv_smul_smul₀ hk0.ne'] at h₁
  have h₂ := hzb.add (hz.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk)))
  rw [sub_smul, one_smul, sub_add_sub_cancel] at h₂
  have h := (common_bound ha hc he (hz.smul hki) h₁ h₂).smul hk0.le
  rwa [smul_sub, smul_inv_smul₀ hk0.ne'] at h

theorem common_tpow_slack [Fintype I] [Fintype J] [DecidableEq J]
    {R S L : Sq I} {A B C : Sq J} {n m : ℕ} {k : ℝ}
    {T : Sq (IxPow I n) →ₗ[ℂ] Sq (IxPow J m)}
    (ht : PTP T) (hr : ((k:ℂ) • tpow A m - T (tpow R n)).PosSemidef)
    (hs : T (tpow S n) = tpow B m)
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hl : L.PosSemidef) (hlr : (R-L).PosSemidef) (hls : (S-L).PosSemidef) (hk : 1 ≤ k) :
    L.trace.re ^ n ≤ k * C.trace.re ^ m := by
  have h₁ := ht.1 _ (tpow_mono hl hlr n)
  have h₂ := ht.1 _ (tpow_mono hl hls n)
  rw [map_sub] at h₁
  rw [map_sub,hs] at h₂
  have h₃ := hr.add h₁
  rw [sub_add_sub_cancel] at h₃
  have h := (common_slack (tpow_pd ha m) (tpow_psd hc m) (tpow_mean ha he m)
    (ht.1 _ (tpow_psd hl n)) h₃ h₂ hk).trace_nonneg
  rw [trace_sub,ht.2,trace_smul] at h
  have h' := (sub_nonneg.mp h).1
  have hreal (z : ℂ) : (k • z).re = k*z.re := by
    have he : k • z = (k:ℂ)*z := RCLike.real_smul_eq_coe_mul (K := ℂ) k z
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  simpa only [tpow_trace_re hl, hreal, tpow_trace_re hc] using h'

theorem tpow_smul (c : ℂ) (A : Sq I) (n : ℕ) :
    tpow (c • A) n = c^n • tpow A n := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    rfl
  | succ n ih =>
    change (c • A) ⊗ₖ tpow (c • A) n = c^(n+1) • (A ⊗ₖ tpow A n)
    rw [ih,smul_kronecker,kronecker_smul,smul_smul,pow_succ']

theorem psd_scalar_one [DecidableEq I] {b : ℝ} (hb : 0 ≤ b) :
    ((b:ℂ) • (1 : Sq I)).PosSemidef := by
  have h : b • (1 : Sq I) = (b:ℂ) • (1 : Sq I) :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) b _
  rw [← h]
  exact PosSemidef.one.smul hb

theorem tpow_floor [DecidableEq I] {A : Sq I} {b : ℝ}
    (hb : 0 ≤ b) (ha : (A - (b:ℂ) • 1).PosSemidef) (m : ℕ) :
    (tpow A m - ((b^m:ℝ):ℂ) • 1).PosSemidef := by
  have h := tpow_mono (psd_scalar_one hb) ha m
  rw [tpow_smul, tpow_one, ← Complex.ofReal_pow] at h
  exact h

theorem slack_two [Fintype I] [DecidableEq I] {W A P N : Sq I} {b δ : ℝ}
    (hp : P.PosSemidef) (hn : N.PosSemidef) (he : W-A=P-N) (ht : P.trace.re ≤ δ)
    (ha : (A-(b:ℂ) • 1).PosSemidef) (hb : δ ≤ b) :
    ((2:ℂ) • A-W).PosSemidef := by
  have hg := psd_scalar_one (I := I) (sub_nonneg.mpr (ht.trans hb))
  rw [Complex.ofReal_sub,sub_smul] at hg
  have h := (ha.add hg).add (trace_dominates hp)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h
  have hm : (2:ℂ) • A - W = A-P+N := by
    rw [two_smul, sub_eq_iff_eq_add.mp he]
    abel
  rw [hm]
  exact h.add hn

end QCert
#print axioms QCert.common_slack
#print axioms QCert.common_tpow_slack
#print axioms QCert.tpow_smul
#print axioms QCert.psd_scalar_one
#print axioms QCert.tpow_floor
#print axioms QCert.slack_two
