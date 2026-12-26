import QuantumCommon.OrderShortBeta

/-! The second-row maximum multiplies, including at zero endpoints. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B : Sq I} {C D : Sq J}

theorem short_beta_tensor (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) :
    shortBeta (A ⊗ₖ C) (B ⊗ₖ D) = shortBeta A B * shortBeta C D := by
  have ep := profile_tensor ha hb hc hd (Set.left_mem_Icc.mpr zero_le_one)
  rcases (profile_nn ha hb 0 ⟨le_rfl,zero_le_one⟩).eq_or_lt with e|hp
  · rw [← e,zero_mul] at ep
    rw [short_beta_zero ep,short_beta_zero e.symm,zero_mul]
  rcases (profile_nn hc hd 0 ⟨le_rfl,zero_le_one⟩).eq_or_lt with e|hq
  · rw [← e,mul_zero] at ep
    rw [short_beta_zero ep,short_beta_zero e.symm,mul_zero]
  have h₁ := short_beta_max ha hb hp
  obtain ⟨_,hβ,W,hw,hA,hB⟩ := h₁.1
  obtain ⟨h₂,Z,hz,hC,hD,hlim⟩ := short_beta_cancel hc hd hq hw
  have hγ := h₂.1.2.1
  have ht : IsQuantumState (W ⊗ₖ Z) :=
    ⟨hw.1.kronecker hz.1,by rw [trace_kronecker,hw.2,hz.2,one_mul]⟩
  have h₃ : (A ⊗ₖ C - (commonProfile (A ⊗ₖ C) (B ⊗ₖ D) 0:ℂ) • (W ⊗ₖ Z)).PosSemidef := by
    rw [ep,short_tensor_mul]
    exact short_kron_le ha
      (hz.1.smul (show (0:ℂ) ≤ (commonProfile C D 0:ℂ) by exact_mod_cast hq.le)) hA hC
  have h₄ : (B ⊗ₖ D - ((shortBeta A B * shortBeta C D:ℝ):ℂ) • (W ⊗ₖ Z)).PosSemidef := by
    rw [short_tensor_mul]
    exact short_kron_le hb
      (hz.1.smul (show (0:ℂ) ≤ (shortBeta C D:ℂ) by exact_mod_cast hγ.le)) hB hD
  have hu : 0 < commonProfile (A ⊗ₖ C) (B ⊗ₖ D) 0 := by rw [ep]; exact mul_pos hp hq
  have hv := mul_pos hβ hγ
  have h := short_beta_max (ha.kronecker hc) (hb.kronecker hd) hu
  refine le_antisymm ?_ (h.2 ⟨hu,hv,_,ht,h₃,h₄⟩)
  obtain ⟨_,hδ,V,hV,h₅,h₆⟩ := h.1
  have e := short_normalized_unique (ha.kronecker hc) (hb.kronecker hd) hu rfl hV h₅
    (order_tilt_of_scaled hu hδ h₆) ht h₃ (order_tilt_of_scaled hu hv h₄)
  rw [e] at h₆
  apply (div_le_iff₀ hγ).mp
  refine h₁.2 ⟨hp,div_pos hδ hγ,W,hw,hA,hlim _ _ ?_⟩
  rwa [← short_tensor_mul,div_mul_cancel₀ _ hγ.ne']

theorem short_beta_power (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    shortBeta (tpow A n) (tpow B n) = shortBeta A B ^ n := by
  induction n with
  | zero =>
    have e : commonProfile (1 : Sq Unit) 1 0 = 1 :=
      (profile_tpow ha hb 0 (Set.left_mem_Icc.mpr zero_le_one)).trans (pow_zero _)
    have ht : IsQuantumState (1 : Sq Unit) := ⟨PosSemidef.one,by simp⟩
    have hp : 0 < commonProfile (1 : Sq Unit) 1 0 := by rw [e]; exact zero_lt_one
    have h := short_beta_max ht.1 ht.1 hp
    rw [pow_zero]
    change shortBeta (1 : Sq Unit) 1 = 1
    refine le_antisymm ?_ (h.2 ⟨hp,zero_lt_one,1,ht,?_,?_⟩)
    · obtain ⟨_,_,W,hw,_,h'⟩ := h.1
      have hu := (Complex.nonneg_iff.mp h'.trace_nonneg).1
      rwa [trace_sub,trace_smul,hw.2,ht.2,smul_eq_mul,mul_one,Complex.sub_re,
        Complex.one_re,Complex.ofReal_re,sub_nonneg] at hu
    · rw [e, Complex.ofReal_one,one_smul,sub_self]; exact PosSemidef.zero
    · rw [Complex.ofReal_one,one_smul,sub_self]; exact PosSemidef.zero
  | succ n ih =>
    change shortBeta (A ⊗ₖ tpow A n) (B ⊗ₖ tpow B n) = _
    rw [short_beta_tensor ha hb (tpow_psd ha n) (tpow_psd hb n),ih,pow_succ']

end QuantumCommon
