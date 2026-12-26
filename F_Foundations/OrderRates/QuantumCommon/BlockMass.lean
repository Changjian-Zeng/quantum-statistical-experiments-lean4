import QuantumCommon.PerfectBridge
import QuantumCommon.OutputLaw
import QuantumCommon.ExponentCut
import QuantumCommon.RateWitness

/-! A different common lower bound can be used at each input length. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter
open scoped ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Input matrices may already describe an entire block. -/
theorem transfer_mass {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {R S L : Sq I} {A B C : Sq J} {k : ℝ} {T : Sq I →ₗ[ℂ] Sq J}
    (ht : PTP T) (hr : ((k:ℂ) • A - T R).PosSemidef)
    (hs : T S = B) (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hl : L.PosSemidef) (hlr : (R-L).PosSemidef) (hls : (S-L).PosSemidef) (hk : 1 ≤ k) :
    L.trace.re ≤ k * C.trace.re := by
  have h₁ := ht.1 _ hlr
  have h₂ := ht.1 _ hls
  rw [map_sub] at h₁
  rw [map_sub,hs] at h₂
  have h₃ := hr.add h₁
  rw [sub_add_sub_cancel] at h₃
  have h := (common_slack ha hc he (ht.1 _ hl) h₃ h₂ hk).trace_nonneg
  rw [trace_sub,ht.2,trace_smul] at h
  have h' := (sub_nonneg.mp h).1
  have hreal (z : ℂ) : (k • z).re = k*z.re := by
    have he : k • z = (k:ℂ)*z := RCLike.real_smul_eq_coe_mul (K := ℂ) k z
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simpa only [hreal] using h'

def CommonMass (n : ℕ) (s : ℝ) : Prop :=
  ∃ L : Sq (IxPow (Bit ⊕ Bit) n), L.PosSemidef ∧
    (tpow leftR n - L).PosSemidef ∧ (tpow leftS n - L).PosSemidef ∧ s ≤ L.trace.re

theorem exact_common_mass {n m : ℕ} {s : ℝ} (hc : CommonMass n s)
    (h : exactOK n m) : s ≤ rightC.trace.re ^ m := by
  obtain ⟨L,hl,hr,hs,hle⟩ := hc
  obtain ⟨T, ht, h₀, h₁⟩ := h
  have hh := common_trace ht h₀ h₁ (tpow_pd rightR_valid.1 m)
    (tpow_psd rightC_psd m) (tpow_mean rightR_valid.1 rightC_mean m) hl hr hs
  rw [tpow_trace_re rightC_psd] at hh
  exact hle.trans hh

theorem prefix_common_mass {n m k : ℕ} {δ s : ℝ} (hc : CommonMass n s)
    (hk : k ≤ m) (hd : δ ≤ rare ^ k) (h : approxOK δ n m) :
    s ≤ 2 * rightC.trace.re ^ k := by
  obtain ⟨L,hl,hlr,hls,hle⟩ := hc
  obtain ⟨T,ht,hs,hw,herr⟩ := h
  have ht' : (T (tpow leftR n)).trace = (tpow rightR m).trace := by
    rw [ht.2,tpow_trace,tpow_trace,leftR_valid.2,rightR_valid.2,one_pow,one_pow]
  obtain ⟨P,N,hp,hq,he,hh⟩ :=
    dist_split hw (tpow_pd rightR_valid.1 m).1 ht' herr
  obtain ⟨D,hdp,hdm⟩ := truncate_exists Bit hk
  have hdiff := congrArg D he
  rw [map_sub,map_sub,hdm _ rightR_valid.2] at hdiff
  have htrace : (D P).trace.re ≤ δ := by rwa [hdp.2 P]
  have htwo := slack_two (hdp.1 _ hp) (hdp.1 _ hq) hdiff htrace
    (tpow_floor (by norm_num [rare,noise] : 0 ≤ rare) right_floor k) hd
  have hex : (D.comp T) (tpow leftS n) = tpow rightS k := by
    rw [LinearMap.comp_apply,hs,hdm _ rightS_valid.2]
  have hR : (((2:ℝ):ℂ) • tpow rightR k - (D.comp T) (tpow leftR n)).PosSemidef := by
    simpa only [Complex.ofReal_ofNat, LinearMap.comp_apply] using htwo
  have hw' := transfer_mass (ptp_comp hdp ht) hR hex (tpow_pd rightR_valid.1 k)
    (tpow_psd rightC_psd k) (tpow_mean rightR_valid.1 rightC_mean k)
    hl hlr hls (by norm_num)
  rw [tpow_trace_re rightC_psd] at hw'
  exact hle.trans hw'

/-- The same bound works for every error schedule which permits a sufficiently
long prefix, with no independence assumption on repeated approximate outputs. -/
theorem schedule_upper {F : ℕ → ℕ → Prop} {r c : ℝ} {δ : ℕ → ℝ}
    (hr : 0 ≤ r)
    (hout : ∀ n m, F n m → ∀ k : ℕ, k ≤ m → δ n ≤ rare^k → (k:ℝ) ≤ r*n+c)
    (hcut : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r*n+c < (k:ℝ) ∧ δ n ≤ rare^k) :
    limsup (QRate.best F) atTop ≤ r := by
  apply best_affine_limsup (c := c) hr
  filter_upwards [hcut] with n hn m hm
  obtain ⟨k,hk,hd⟩ := hn
  have hmk : m < k := lt_of_not_ge fun h => hk.not_ge (hout n m hm k h hd)
  exact hout n m hm m le_rfl (hd.trans
    (pow_le_pow_of_le_one (by norm_num [rare,noise]) (by norm_num [rare,noise]) hmk.le))

end QuantumCommon
