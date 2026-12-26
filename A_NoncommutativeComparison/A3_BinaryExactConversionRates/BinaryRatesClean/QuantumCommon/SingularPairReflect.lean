import QuantumCommon.MaskChannel
import QuantumCommon.SingularPairPower
import QuantumCommon.SingularPairWeigh

/-! Exact saturation of the shorted trace reflects from any nonempty
tensor power. The argument uses neither nonsingularity of the states
nor positivity of their common mass. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {n : ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem constant_word (i : I) (n : ℕ) :
    ∃ z : IxPow I n, ∀ a : I → ℝ, wordWeight a n z = (a i)^n := by
  induction n with
  | zero => exact ⟨(),fun _ => (pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(i,z), fun a => ?_⟩
    change a i * wordWeight a n z = _
    rw [hz,pow_succ']

private theorem coord_le {V : Sq I} {a b : I → ℝ} (hv : IsUnit V)
    (ha : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (hb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    (he : (B-A).PosSemidef) (i : I) : a i ≤ b i := by
  have heq (Z : Sq I) :
      V⁻¹ * (V * Z * Vᴴ) * (V⁻¹)ᴴ = Z := by
    have h := Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
      ← conjTranspose_mul,h,conjTranspose_one,Matrix.mul_one]
  have h := he.mul_mul_conjTranspose_same V⁻¹
  rw [Matrix.mul_sub,Matrix.sub_mul,ha,hb,heq,heq] at h
  have hi := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  rwa [Matrix.sub_apply,diagonal_apply_eq,diagonal_apply_eq,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re,sub_nonneg] at hi

theorem tpow_order_reflect (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hn : 0 < n) (he : (tpow B n - tpow A n).PosSemidef) : (B-A).PosSemidef := by
  obtain ⟨V,a,b,hv,_,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨hu,ea',eb',_⟩ := tensor_pair_coordinates hv ea eb n
  rw [ea,eb]
  apply mask_difference
  intro i
  obtain ⟨z,hz⟩ := constant_word i n
  have h := coord_le hu ea' eb' he z
  rw [hz,hz] at h
  exact le_of_not_gt fun hgt => (pow_lt_pow_left₀ hgt (h₂ i) hn.ne').not_ge h

omit [DecidableEq I] in
private theorem psd_eq_trace {P Z : Sq I} (hp : (P-Z).PosSemidef)
    (ht : P.trace.re ≤ Z.trace.re) : P = Z := by
  apply sub_eq_zero.mp
  apply hp.trace_eq_zero_iff.mp
  have h := Complex.nonneg_iff.mp hp.trace_nonneg
  exact Complex.ext (le_antisymm (by rw [trace_sub,Complex.sub_re]; exact sub_nonpos.mpr ht)
    h.1) h.2.symm

theorem profile_zero_reflect (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hn : 0 < n)
    (he : commonProfile (tpow A n) (tpow B n) 0 ≤
      sSup (commonTraces (tpow A n) (tpow B n))) :
    commonProfile A B 0 ≤ sSup (commonTraces A B) := by
  obtain ⟨W,hw,haw,_,⟨t,hbw⟩,ht,_⟩ := profile_zero_short ha hb
  have ha' := tpow_psd ha n
  have hb' := tpow_psd hb n
  have hw' := tpow_psd hw n
  obtain ⟨S,_,_,_,_,hs,hm⟩ := profile_zero_short ha' hb'
  have hW : S = tpow W n := by
    apply psd_eq_trace
    · apply hm _ hw' (tpow_mono hw haw n)
      apply range_le_of_scaled_bound hw' hb' (t := (n:ℝ)*t)
      have h := tpow_mono hw hbw n
      rw [tiltRow_tpow] at h
      exact h
    · rw [hs,profile_tpow ha hb n (s := 0) ⟨le_rfl,zero_le_one⟩,
        tpow_trace_re hw,ht]
  obtain ⟨Z,hz,haz,hbz,heq⟩ := (common_trace_max ha' hb').1
  have hZ : S = Z := by
    apply psd_eq_trace
    · apply hm _ hz haz
      apply range_le_of_scaled_bound hz hb' (t := 0)
      simpa using hbz
    · exact hs.le.trans (he.trans_eq heq)
  have hbw' : (B-W).PosSemidef := by
    apply tpow_order_reflect hw hb hn
    rwa [← hW,hZ]
  exact (common_trace_max ha hb).2 ⟨W,hw,haw,hbw',ht.symm⟩

end QuantumCommon
