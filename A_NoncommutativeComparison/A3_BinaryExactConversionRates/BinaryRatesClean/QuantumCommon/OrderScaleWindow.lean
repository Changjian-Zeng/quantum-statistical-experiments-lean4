import QuantumCommon.OrderReduce
import QuantumCommon.OrderScaleLoss
import QuantumCommon.OrderSourceRealBase

/-! An integer displacement of less than one in the output length
costs only a fixed factor. This remains uniform over all block sizes
for a fixed, nonorthogonal auxiliary pair. -/
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
    {A B : Sq I} {K L : Sq κ} {x y t r z : ℝ}

private theorem window_scalar (hz : 0 < z) (he : x = z^r)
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
private theorem window_trim {W : Sq I} (hw : W.PosSemidef) (hx : x ≤ y)
    (h : (A - (y:ℂ) • W).PosSemidef) : (A - (x:ℂ) • W).PosSemidef := by
  have h' := hw.smul (show (0:ℂ) ≤ ((y-x:ℝ):ℂ) by exact_mod_cast (sub_nonneg.mpr hx))
  rw [Complex.ofReal_sub,sub_smul] at h'
  simpa only [sub_add_sub_cancel] using h.add h'

theorem overlap_window_base (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hz : 0 < z)
    (he : log (x/y) = r*t) (hxe : x = z^r)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : ℕ, (j:ℝ) ≤ r*i → r*i < (j:ℝ)+1 →
      fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) i j →
      c * z^j ≤ maximalMass A (tiltRow B t) j := by
  obtain ⟨V,hv,hvn,hvk,hpush⟩ := uniform_right hk.1 hl.1 hne
  obtain ⟨a,h₀,hloss⟩ := scale_loss_state hk hv hvn hvk
  have hye := real_lattice_balance hx.1 hy.1 hz he hxe
  have hz' := div_pos hz (exp_pos t)
  let b := min (min 1 z) (min 1 (z / exp t))
  let c := a * b
  have hc : 0 < c := mul_pos h₀ (lt_min (lt_min zero_lt_one hz) (lt_min zero_lt_one hz'))
  refine ⟨c,hc,?_⟩
  intro i j h₁ h₂ h
  obtain ⟨T,hA,hB⟩ := source_common_map ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hk hl h
  have hp := pow_pos hx.1 i
  have hq := pow_pos hy.1 i
  have hV := hpush T (tpow_psd ha.1 j) (tpow_psd hb.1 j) hp hq hA hB
  obtain ⟨W,hw,hW,hW'⟩ := hloss _ _ _ _ _ hp hq T hA hV
  have trim {u w : ℝ} (hu : 0 < u) (hwu : w = u^r) (hle : b ≤ min 1 u) :
      c * u^j ≤ a * w^i := by
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hle (pow_pos hu j).le).trans
      (window_scalar hu hwu h₁ h₂)) h₀.le
  have es : exp (j*t) = (c*z^j) / (c*(z/exp t)^j) := by
    rw [Real.exp_nat_mul,mul_div_mul_left _ _ hc.ne',div_pow,div_div_cancel₀ (pow_pos hz j).ne']
  unfold maximalMass
  rw [tiltRow_tpow,tiltRow,es]
  exact (weighted_mass_psd_iff (tpow_psd ha.1 j) (tpow_psd hb.1 j)
    (mul_pos hc (pow_pos hz j)) (mul_pos hc (pow_pos hz' j))).mp
    ⟨W,hw,window_trim hw.1 (trim hz hxe (min_le_left _ _)) hW,
      window_trim hw.1 (trim hz' hye (min_le_right _ _)) hW'⟩

theorem overlap_window (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hr : 0 < r)
    (he : log (x/y) = r*t) (hxR : x = commonRoot A (tiltRow B t)^r)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : ℕ, (j:ℝ) ≤ r*i → r*i < (j:ℝ)+1 →
      fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) i j →
      c * commonRoot A (tiltRow B t)^j ≤ maximalMass A (tiltRow B t) j := by
  have hp : 0 < commonRoot A (tiltRow B t) := by
    refine lt_of_le_of_ne (psd_root_nn ha.1 (tiltRow_psd hb.1 t)) fun h => ?_
    rw [← h,Real.zero_rpow hr.ne'] at hxR
    exact hx.1.ne' hxR
  exact overlap_window_base hx hy ha hb hp he hxR hk hl hne

end QuantumCommon
