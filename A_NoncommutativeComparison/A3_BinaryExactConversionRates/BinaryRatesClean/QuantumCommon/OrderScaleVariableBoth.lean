import QuantumCommon.OrderScaleVariable

/-! The same cutoff works if either row has a protected spectrum,
even if which row is protected varies with every block length. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {x y t r s d z : ℝ}

private theorem varying_scalar (hz : 0 < z) (he : x = z^r)
    {i j : ℕ} (h₁ : (j:ℝ) ≤ r*i) (h₂ : r*i < (j:ℝ)+1) :
    min 1 z * z^j ≤ x^i := by
  rw [he,← Real.rpow_mul_natCast hz.le]
  rcases le_total z 1 with h|h
  · rw [min_eq_right h,mul_comm,← pow_succ,← Real.rpow_natCast z (j+1)]
    apply Real.rpow_le_rpow_of_exponent_ge hz h
    simpa only [Nat.cast_add,Nat.cast_one] using h₂.le
  · rw [min_eq_left h,one_mul,← Real.rpow_natCast z j]
    exact Real.rpow_le_rpow_of_exponent_le h h₁

omit [Fintype I] [DecidableEq I] in
private theorem varying_trim {W : Sq I} (hw : W.PosSemidef) (hx : x ≤ y)
    (h : (A - (y:ℂ) • W).PosSemidef) : (A - (x:ℂ) • W).PosSemidef := by
  have h' := hw.smul (show (0:ℂ) ≤ ((y-x:ℝ):ℂ) by exact_mod_cast (sub_nonneg.mpr hx))
  rw [Complex.ofReal_sub,sub_smul] at h'
  simpa only [sub_add_sub_cancel] using h.add h'

theorem right_floor_bound (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hz : 0 < z)
    (he : log (x/y) = r*t) (hxe : x = z^r) (hd : 0 < d) (hd1 : d ≤ 1)
    {κ : Type} [Fintype κ] [DecidableEq κ] {K L E : Sq κ}
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (hE : E.PosSemidef) (hee : E*E = E) (hel : E*L = L)
    (hld : (L - (d:ℂ) • E).PosSemidef)
    {i j : ℕ} (h₁ : (j:ℝ) ≤ r*i) (h₂ : r*i < (j:ℝ)+1)
    (h : fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) i j) :
    d * min (min 1 z) (min 1 (z / exp t)) * z^j ≤ maximalMass A (tiltRow B t) j := by
  have hye := real_lattice_balance hx.1 hy.1 hz he hxe
  have hz' := div_pos hz (exp_pos t)
  let b := min (min 1 z) (min 1 (z / exp t))
  let c := d * b
  have hc : 0 < c := mul_pos hd (lt_min (lt_min zero_lt_one hz) (lt_min zero_lt_one hz'))
  obtain ⟨T,hA,hB⟩ := source_common_map ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hk hl h
  have hlk : L*K ≠ 0 := by
    intro h₀
    apply hne
    simpa only [conjTranspose_mul,hk.1.1.eq,hl.1.1.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose h₀
  obtain ⟨W,hw,hW',hW⟩ := uniform_weights hl hk hlk hE hee hel hd hld
    (tpow_psd hb.1 j) (tpow_psd ha.1 j) (pow_pos hy.1 i) (pow_pos hx.1 i) T hB hA
  have trim {u w : ℝ} (hu : 0 < u) (hwu : w = u^r) (hle : b ≤ min 1 u) :
      c * u^j ≤ d * w^i := by
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hle (pow_pos hu j).le).trans
      (varying_scalar hu hwu h₁ h₂)) hd.le
  have es : exp (j*t) = (c*z^j) / (c*(z/exp t)^j) := by
    rw [Real.exp_nat_mul,mul_div_mul_left _ _ hc.ne',div_pow,div_div_cancel₀ (pow_pos hz j).ne']
  unfold maximalMass
  rw [tiltRow_tpow,tiltRow,es]
  exact (weighted_mass_psd_iff (tpow_psd ha.1 j) (tpow_psd hb.1 j)
    (mul_pos hc (pow_pos hz j)) (mul_pos hc (pow_pos hz' j))).mp
    ⟨W,hw,varying_trim hw.1 ((trim hz hxe (min_le_left _ _)).trans
        (mul_le_of_le_one_left (pow_pos hx.1 i).le hd1)) hW,
      varying_trim hw.1 (trim hz' hye (min_le_right _ _)) hW'⟩

theorem variable_both_exclusion
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hxR : x = commonRoot A (tiltRow B t)^r)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hmin : commonProfile A (tiltRow B t) s = commonRoot A (tiltRow B t))
    (hbad : commonRoot A (tiltRow B t) ∉ commonTraces A (tiltRow B t))
    (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {K L E : Sq κ},
      IsQuantumState K → IsQuantumState L → K*L ≠ 0 → E.PosSemidef → E*E=E →
      ((E*K=K ∧ (K - (d:ℂ) • E).PosSemidef) ∨ (E*L=L ∧ (L - (d:ℂ) • E).PosSemidef)) →
      ¬ fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) i ⌊r*i⌋₊ := by
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonRoot A (tiltRow B t) :=
    (psd_root_nn ha.1 hb').lt_of_ne fun h₀ =>
      hx.1.ne' (hxR.trans (by rw [← h₀,zero_rpow hr.ne']))
  have hc := mul_pos hd (lt_min (lt_min zero_lt_one hp)
    (lt_min zero_lt_one (div_pos hp (exp_pos t))))
  obtain ⟨N,hN⟩ := interior_floor_drop ha.1 hb' hr hs hp hmin hbad hc
  refine ⟨N,?_⟩
  intro i hi κ f g K L E hk hl hne hE hee hs' H
  apply (hN i hi).not_ge
  have h₁ : (⌊r*i⌋₊:ℝ) ≤ r*i := Nat.floor_le (by positivity)
  have h₂ := Nat.lt_floor_add_one (r*i)
  rcases hs' with ⟨hek,hkd⟩|⟨hel,hld⟩
  · exact uniform_floor_bound hx hy ha hb hp he hxR hd hd1 hk hl hne hE hee hek hkd h₁ h₂ H
  · exact right_floor_bound hx hy ha hb hp he hxR hd hd1 hk hl hne hE hee hel hld h₁ h₂ H

end QuantumCommon
