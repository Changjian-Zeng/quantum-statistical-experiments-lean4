import QuantumCommon.SingularPairProfile

/-! For normalized pairs, pointwise profiles are at most one. This
puts a dimension-free upper bound on the additive tensor gain. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Sq I} {C D : Sq J}

theorem root_trace_bounds (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : 0 < A.trace.re) (htb : 0 < B.trace.re) :
    commonRoot A B ≤ A.trace.re ∧ commonRoot A B ≤ B.trace.re := by
  constructor
  · apply (root_bracket (psd_mass_nn ha hb) (psd_root_limit ha hb)
      zero_lt_one hta zero_lt_one).2
    intro n
    rw [← tpow_trace_re ha]
    exact csSup_le ⟨_,common_has_zero (tpow_psd ha n) (tpow_psd hb n)⟩ subtrace_le
  · apply (root_bracket (psd_mass_nn ha hb) (psd_root_limit ha hb)
      zero_lt_one htb zero_lt_one).2
    intro n
    rw [← tpow_trace_re hb]
    apply csSup_le ⟨_,common_has_zero (tpow_psd ha n) (tpow_psd hb n)⟩
    rintro _ ⟨Z,hz,h₁,h₂,rfl⟩
    exact subtrace_le (A := tpow B n) (B := tpow A n) ⟨Z,hz,h₂,h₁,rfl⟩

theorem profile_le_one (ha : IsQuantumState A) (hb : IsQuantumState B)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : commonProfile A B s ≤ 1 := by
  obtain ⟨t,ht⟩ := (profile_attained ha.1 hb.1 hs).1
  have hta : A.trace.re = 1 := by rw [ha.2,Complex.one_re]
  have htb : (tiltRow B t).trace.re = exp t := by
    rw [tiltRow,trace_smul,hb.2,smul_eq_mul,mul_one,Complex.ofReal_re]
  have h := root_trace_bounds ha.1 (tiltRow_psd hb.1 t)
    (by rw [hta]; exact zero_lt_one) (by rw [htb]; exact exp_pos t)
  rw [hta,htb] at h
  rw [← ht]
  rcases le_total 0 t with hpos | hneg
  · apply le_trans (mul_le_mul_of_nonneg_left h.1 (exp_pos _).le)
    rw [mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.1 hpos))
  · apply le_trans (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have he := mul_le_mul_of_nonpos_right hs.2 hneg
    rw [one_mul] at he
    linarith only [he]

theorem root_tensor_upper (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) :
    commonRoot (A ⊗ₖ C) (B ⊗ₖ D) ≤ min (commonRoot A B) (commonRoot C D) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      commonRoot (A ⊗ₖ C) (B ⊗ₖ D) ≤ commonProfile A B s * commonProfile C D s :=
    (profile_min (ha.1.kronecker hc.1) (hb.1.kronecker hd.1)).2
      ⟨s,hs,profile_tensor ha.1 hb.1 hc.1 hd.1 hs⟩
  apply le_min
  · obtain ⟨s,hs,he⟩ := (profile_min ha.1 hb.1).1
    exact (h s hs).trans ((mul_le_of_le_one_right (profile_nn ha.1 hb.1 s hs)
      (profile_le_one hc hd hs)).trans_eq he)
  · obtain ⟨s,hs,he⟩ := (profile_min hc.1 hd.1).1
    exact (h s hs).trans ((mul_le_of_le_one_left (profile_nn hc.1 hd.1 s hs)
      (profile_le_one ha hb hs)).trans_eq he)

theorem root_tensor_gap (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) :
    commonRoot (A ⊗ₖ C) (B ⊗ₖ D) - commonRoot A B * commonRoot C D ≤ 1/4 := by
  have hu := root_tensor_upper ha hb hc hd
  rcases le_total (commonRoot A B) (commonRoot C D) with h | h
  · rw [min_eq_left h] at hu
    nlinarith only [hu,sq_nonneg (commonRoot A B - 1/2),
      mul_le_mul_of_nonneg_left h (psd_root_nn ha.1 hb.1)]
  · rw [min_eq_right h] at hu
    nlinarith only [hu,sq_nonneg (commonRoot C D - 1/2),
      mul_le_mul_of_nonneg_right h (psd_root_nn hc.1 hd.1)]

end QuantumCommon
