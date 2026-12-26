import QuantumCommon.OrderShortPower
import QuantumCommon.OrderGlue

/-! Recover a unique one-copy state from any saturated many-copy
joint order witness. The reduction is independent of the auxiliary. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1450000

variable {I : Type} [Fintype I] [DecidableEq I] {A B W Z : Sq I}
    {x y z : ℝ} {n m : ℕ}

theorem short_normalized_unique (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hx : 0 < x) (he : x = commonProfile A B 0)
    (hw : IsQuantumState W) (hA : (A - (x:ℂ) • W).PosSemidef)
    (hwB : ∃ t, (tiltRow B t - (x:ℂ) • W).PosSemidef)
    (hz : IsQuantumState Z) (hA' : (A - (x:ℂ) • Z).PosSemidef)
    (hzB : ∃ t, (tiltRow B t - (x:ℂ) • Z).PosSemidef) : W = Z := by
  have hpos : (0:ℂ) ≤ (x:ℂ) := by exact_mod_cast hx.le
  apply smul_right_injective _ (show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne')
  refine short_unique ha hb (hw.1.smul hpos) hA hwB ?_ (hz.1.smul hpos) hA' hzB ?_
  · rw [trace_smul,hw.2,smul_eq_mul,mul_one,Complex.ofReal_re,he]
  · rw [trace_smul,hz.2,smul_eq_mul,mul_one,Complex.ofReal_re,he]

theorem short_transfer_core (ha : A.PosSemidef) (hb : B.PosSemidef) (hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (he : x^n = commonProfile A B 0 ^ m)
    (h : ∃ U : Sq (IxPow I m), IsQuantumState U ∧
        (tpow A m - ((x^n:ℝ):ℂ) • U).PosSemidef ∧
        (tpow B m - ((y^n:ℝ):ℂ) • U).PosSemidef) :
    ∃! V : Sq I, IsQuantumState V ∧
      (A - (commonProfile A B 0:ℂ) • V).PosSemidef ∧
      (B - (exp (n*log y/m):ℂ) • V).PosSemidef := by
  obtain ⟨U,hU,hAU,hBU⟩ := h
  let r := commonProfile A B 0
  have hr : 0 < r := by
    have hn := profile_nn ha hb 0 ⟨le_rfl,zero_le_one⟩
    refine lt_of_le_of_ne hn ?_
    intro e
    change x^n = r^m at he
    rw [← e,zero_pow hm.ne'] at he
    exact (pow_pos hx n).ne' he
  obtain ⟨P,hp,hAP,_,hBP,ep,_⟩ := profile_zero_short ha hb
  obtain ⟨V,hV,eV⟩ := order_normalize hp hr ep
  have e : ((x^n:ℝ):ℂ) • tpow V m = tpow P m := by
    have h' : P = tiltRow V (log r) := by rw [tiltRow,exp_log hr,eV]
    rw [h',tiltRow_tpow,tiltRow,exp_nat_mul,exp_log hr,he]
  have em : x^n = commonProfile (tpow A m) (tpow B m) 0 := by
    rw [profile_tpow ha hb m ⟨le_rfl,zero_le_one⟩,he]
  have ht : IsQuantumState (tpow V m) :=
    ⟨tpow_psd hV.1 m,by rw [tpow_trace,hV.2,one_pow]⟩
  obtain ⟨hA,hB,_⟩ := short_power ha hb hp hAP hBP ep m
  have eu := short_normalized_unique (tpow_psd ha m) (tpow_psd hb m)
    (pow_pos hx n) em hU hAU (order_tilt_of_scaled (pow_pos hx n) (pow_pos hy n) hBU)
    ht (by rwa [e]) (by rwa [e])
  rw [eu] at hBU
  have hBV := (scaled_tpow_order_iff hy hV.1 hb n hm).mp hBU
  have hAV : (A - (r:ℂ) • V).PosSemidef := by rwa [eV]
  refine ⟨V,⟨hV,hAV,hBV⟩,?_⟩
  rintro W ⟨hw,hwA,hwB⟩
  exact short_normalized_unique ha hb hr rfl hw hwA
    (order_tilt_of_scaled hr (exp_pos _) hwB) hV hAV
    (order_tilt_of_scaled hr (exp_pos _) hBV)

end QuantumCommon
