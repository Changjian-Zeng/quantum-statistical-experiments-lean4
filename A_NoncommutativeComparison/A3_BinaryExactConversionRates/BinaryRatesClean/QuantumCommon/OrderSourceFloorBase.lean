import QuantumCommon.OrderSource
import QuantumCommon.Operational

/-! Exact multiples of a rational floor rate and constant losses
in a strict comparison of scaled common masses. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {n m k : ℕ} {x y t : ℝ}

theorem eventual_floor_ray {F : ℕ → ℕ → Prop} (hn : 0 < n)
    (h : EventuallyFloor F ((m:ℝ)/n)) : ∃ k : ℕ, 0 < k ∧ F (k*n) (k*m) := by
  obtain ⟨N,h⟩ := h
  let k := N+1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (m:ℝ)/n * ((k*n:ℕ):ℝ) = ((k*m:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm (k:ℝ) (n:ℝ),← mul_assoc,div_mul_cancel₀ _ hn',
      mul_comm]
  have hk : N ≤ k*n := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right k hn)
  have h' := h _ hk
  rw [he,Nat.floor_natCast] at h'
  exact ⟨k,Nat.succ_pos N,h'⟩

theorem strict_mass_loss (hx : 0 < x) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hm : 0 < m) (hr : x^n < commonRoot A B ^ m) {r : ℝ} (hp : 0 < r) :
    ∀ᶠ k : ℕ in atTop, x^(k*n)/r < maximalMass A B (k*m) := by
  obtain ⟨z,hz,hz'⟩ := exists_between hr
  have hpz := (pow_pos hx n).trans hz
  have hh := strict_mass_eventually hpz ha hb hm (show z^1 < commonRoot A B ^ m by simpa using hz')
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (pow_pos hx n) hpz).le ((div_lt_one hpz).mpr hz)
  filter_upwards [hh,ht.eventually (gt_mem_nhds hp)] with k hk hk'
  change (x ^ n / z) ^ k < r at hk'
  rw [div_pow,← pow_mul,Nat.mul_comm n k,div_lt_iff₀ (pow_pos hpz k),mul_comm r] at hk'
  rw [Nat.mul_one] at hk
  exact ((div_lt_iff₀ hp).mpr hk').trans hk

omit [Fintype I] [DecidableEq I] in
private theorem floor_trim {W : Sq I} (hw : W.PosSemidef) (hx : x ≤ y)
    (h : (A - (y:ℂ) • W).PosSemidef) : (A - (x:ℂ) • W).PosSemidef := by
  have h' := hw.smul (show (0:ℂ) ≤ ((y-x:ℝ):ℂ) by exact_mod_cast (sub_nonneg.mpr hx))
  rw [Complex.ofReal_sub,sub_smul] at h'
  simpa only [sub_add_sub_cancel] using h.add h'

theorem floor_mass_to_block (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hn : 0 < n)
    (he : (n:ℝ)*log (x/y) = m*t) (hg : x^n / min x y ≤ maximalMass A (tiltRow B t) m) :
    plainBlocks (crossPair x y) (binaryRows A B) (n-1) m := by
  let r := min x y
  have hr : 0 < r := lt_min hx.1 hy.1
  have es : exp (m*t) = (x^n / r) / (y^n / r) := by
    rw [← he,Real.exp_nat_mul,Real.exp_log (div_pos hx.1 hy.1),div_pow,
      div_div_div_cancel_right₀ hr.ne']
  change x^n/r ≤ sSup (commonTraces (tpow A m) (tpow (tiltRow B t) m)) at hg
  rw [tiltRow_tpow,tiltRow,es] at hg
  obtain ⟨W,hw,hA,hB⟩ := (weighted_mass_psd_iff (tpow_psd ha.1 m) (tpow_psd hb.1 m)
    (div_pos (pow_pos hx.1 n) hr) (div_pos (pow_pos hy.1 n) hr)).mpr hg
  have trim {z : ℝ} (hz : 0 < z) (hrz : r ≤ z) : z^(n-1) ≤ z^n/r := by
    rw [le_div_iff₀ hr]
    calc
      _ ≤ z^(n-1)*z := mul_le_mul_of_nonneg_left hrz (pow_pos hz _).le
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hn]
  exact ordinary_from_order ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ ha hb hw
    (floor_trim hw.1 (trim hx.1 (min_le_left _ _)) hA)
    (floor_trim hw.1 (trim hy.1 (min_le_right _ _)) hB)

end QuantumCommon
