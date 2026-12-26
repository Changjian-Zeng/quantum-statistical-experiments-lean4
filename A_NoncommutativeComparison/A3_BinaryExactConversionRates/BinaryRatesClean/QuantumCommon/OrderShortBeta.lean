import QuantumCommon.OrderShortTransferOverlap

/-! The largest second-row share at saturation of the first endpoint.
We use the zero extension when no positive saturated witness exists. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B W : Sq I} {C D Z : Sq J} {x y : ℝ}

def shortScales (A B : Sq I) : Set ℝ :=
  {y | 0 < commonProfile A B 0 ∧ 0 < y ∧ ∃ W : Sq I, IsQuantumState W ∧
    (A - (commonProfile A B 0:ℂ) • W).PosSemidef ∧ (B - (y:ℂ) • W).PosSemidef}

def shortBeta (A B : Sq I) : ℝ := sSup (shortScales A B)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem short_tensor_mul (W : Sq I) (Z : Sq J) (x y : ℝ) :
    ((x*y:ℝ):ℂ) • (W ⊗ₖ Z) = ((x:ℂ) • W) ⊗ₖ ((y:ℂ) • Z) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Complex.ofReal_mul,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
  ring

omit [DecidableEq I] in
theorem short_scale_unit (hw : IsQuantumState W) (h : (W - (y:ℂ) • W).PosSemidef) :
    y ≤ 1 := by
  have h' := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rwa [trace_sub,trace_smul,hw.2,smul_eq_mul,mul_one,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,sub_nonneg] at h'

omit [DecidableEq J] in
theorem short_beta_cancel (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : 0 < commonProfile A B 0) (hz : IsQuantumState Z) :
    IsGreatest (shortScales A B) (shortBeta A B) ∧
    ∃ W : Sq I, IsQuantumState W ∧
      (A - (commonProfile A B 0:ℂ) • W).PosSemidef ∧
      (B - (shortBeta A B:ℂ) • W).PosSemidef ∧
      ∀ U V : Sq J, ((U ⊗ₖ B) - V ⊗ₖ ((shortBeta A B:ℂ) • W)).PosSemidef →
        (U-V).PosSemidef := by
  obtain ⟨P,hp',haP,_,hbP,ep,_⟩ := profile_zero_short ha hb
  obtain ⟨W,hw,ew⟩ := order_normalize hp' hp ep
  have hn : W ≠ 0 := by
    intro h
    simpa [h] using hw.2
  have hAW : (A - (commonProfile A B 0:ℂ) • W).PosSemidef := by rwa [ew]
  have hBW : supportedIn W B := by
    have h := domain_scale (A:=P) (inv_pos.mpr hp) hbP
    rwa [← ew,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one,
      one_smul] at h
  obtain ⟨a,hpos,hBW',hc⟩ := scale_cancel J hb hw.1 hn hBW
  have hg : IsGreatest (shortScales A B) a := by
    refine ⟨⟨hp,hpos,W,hw,hAW,hBW'⟩,?_⟩
    rintro b ⟨_,hpos',V,hv,hAV,hBV⟩
    have e := short_normalized_unique ha hb hp rfl hv hAV
      (order_tilt_of_scaled hp hpos' hBV) hw hAW (order_tilt_of_scaled hp hpos hBW')
    rw [e] at hBV
    apply (div_le_one hpos).mp
    apply short_scale_unit hz
    apply hc
    rw [← short_tensor_mul,div_mul_cancel₀ _ hpos.ne',← one_mul b,
      short_tensor_mul,Complex.ofReal_one,one_smul]
    exact short_kron_le hz.1
      (hw.1.smul (show (0:ℂ) ≤ (b:ℂ) by exact_mod_cast hpos'.le))
      (by rw [sub_self]; exact PosSemidef.zero) hBV
  rw [show shortBeta A B = a from hg.csSup_eq]
  exact ⟨hg,W,hw,hAW,hBW',hc⟩

theorem short_beta_max (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : 0 < commonProfile A B 0) :
    IsGreatest (shortScales A B) (shortBeta A B) := by
  obtain ⟨P,hp',_,_,_,ep,_⟩ := profile_zero_short ha hb
  obtain ⟨W,hw,_⟩ := order_normalize hp' hp ep
  exact (short_beta_cancel ha hb hp hw).1

omit [DecidableEq I] in
theorem short_beta_zero (h : commonProfile A B 0 = 0) : shortBeta A B = 0 := by
  have he : shortScales A B = ∅ := by
    ext y
    simp [shortScales,h]
  rw [shortBeta,he,Real.sSup_empty]

theorem short_beta_mono (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hs : overlapBlocks (binaryRows C D) (binaryRows A B) n m)
    (he : commonProfile C D 0 ^ n = commonProfile A B 0 ^ m) :
    shortBeta C D ^ n ≤ shortBeta A B ^ m := by
  have hp := profile_nn hc.1 hd.1 0 ⟨le_rfl,zero_le_one⟩
  have hq := profile_nn ha.1 hb.1 0 ⟨le_rfl,zero_le_one⟩
  rcases hp.eq_or_lt with e|hp
  · have e' : commonProfile A B 0 = 0 := by
      by_contra h
      rw [← e,zero_pow hn.ne'] at he
      exact (pow_pos (hq.lt_of_ne (Ne.symm h)) m).ne he
    rw [short_beta_zero e.symm,short_beta_zero e',zero_pow hn.ne',zero_pow hm.ne']
  have hq' : 0 < commonProfile A B 0 := by
    refine hq.lt_of_ne ?_
    intro e
    rw [← e,zero_pow hm.ne'] at he
    exact (pow_pos hp n).ne' he
  obtain ⟨_,hy,W,hw,hc',hd'⟩ := (short_beta_max hc.1 hd.1 hp).1
  obtain ⟨V,⟨hv,ha',hb'⟩,_⟩ := short_transfer_overlap ha hb hc hd hn hm hs he hw
    hc' hd' rfl hp hy
  have ht : exp (n * log (shortBeta C D)/m) ≤ shortBeta A B :=
    (short_beta_max ha.1 hb.1 hq').2 ⟨hq',exp_pos _,V,hv,ha',hb'⟩
  have h := pow_le_pow_left₀ (exp_pos _).le ht m
  rwa [← exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0),
    exp_nat_mul,exp_log hy] at h

end QuantumCommon
