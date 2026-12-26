import QuantumSpectral.UniformMax

/-! Continuity of the single-pair root across rank changes. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {Z : Type} [TopologicalSpace Z]
    {X Y : Z → Space m} {d r : Z → ℝ}
    (hx : ∀ z, (X z).PosSemidef) (hy : ∀ z, (Y z).PosSemidef)
    (cx : Continuous X) (cy : Continuous Y) (cd : Continuous d) (cr : Continuous r)
include hx hy cx cy cd cr

theorem pair_block_continuous (n : ℕ) :
    Continuous (fun z => blockLoss {X z} {Y z} (d z) (r z) n) := by
  let E := {e : Space (m^n) // Eff e}
  let A := fun z => (scale (d z) n : ℂ) • matTensorPow (X z) n
  let B := fun z => (scale (r z) n : ℂ) • matTensorPow (Y z) n
  let f := fun p : Z × E => risk (A p.1) (B p.1) p.2.val
  let L := fun z => blockLoss {X z} {Y z} (d z) (r z) n
  have ca : Continuous A := by
    unfold A scale
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul cd))).smul ((word_continuous n).comp cx)
  have cb : Continuous B := by
    unfold B scale
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul cr))).smul ((word_continuous n).comp cy)
  have cf : Continuous f := by
    have ce : Continuous (fun p : Z × E => p.2.val) := continuous_subtype_val.comp continuous_snd
    exact (Complex.continuous_re.comp
      (((ca.comp continuous_fst).mul (continuous_const.sub ce)).matrix_trace)).add
        (Complex.continuous_re.comp (((cb.comp continuous_fst).mul ce).matrix_trace))
  have lower (z : Z) (e : E) : L z ≤ f (z,e) := by
    have posA : IsPositiveFamily (blockRows {X z} (d z) n) := by
      rw [← left_root_psd _ (by simpa using hx z)]
      exact positive_left _ _
    have posB : IsPositiveFamily (blockRows {Y z} (r z) n) := by
      rw [← right_root_psd _ (by simpa using hy z)]
      exact positive_right _ _
    refine Allows.loss_le posA posB ((singleton_nonempty _).image _)
      ((singleton_nonempty _).image _) ⟨e.val,e.property,?_⟩
    simp [blockRows,A,B,f]
  have upper (z : Z) : ∃ e : E, f (z,e) ≤ L z := by
    obtain ⟨e,he,b⟩ := block_optimal_psd isCompact_singleton isCompact_singleton
      (singleton_nonempty (X z)) (singleton_nonempty (Y z))
      (by simpa using hx z) (by simpa using hy z) (d z) (r z) n
    exact ⟨⟨e,he⟩,b _ ⟨_,rfl,rfl⟩ _ ⟨_,rfl,rfl⟩⟩
  have : CompactSpace E := isCompact_iff_compactSpace.mp (effect_compact (m^n))
  change Continuous L
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro b
    have eq : L ⁻¹' Iic b = Prod.fst '' (f ⁻¹' Iic b) := by
      ext z
      constructor
      · intro hz
        obtain ⟨e,he⟩ := upper z
        exact ⟨(z,e),he.trans hz,rfl⟩
      · rintro ⟨⟨z,e⟩,h,rfl⟩
        exact (lower z e).trans h
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_Iic.preimage cf)
  · intro z a h
    obtain ⟨e,he⟩ := upper z
    have c : Continuous (fun w => f (w,e)) := cf.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(c.tendsto z).eventually_lt_const (he.trans_lt h)] with w hw
    exact (lower w e).trans_lt hw

omit hx hy cx cy cd cr in
theorem eventual_lower_multiple {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {l a : ℝ}
    (lim : Tendsto (fun n : ℕ => (f n)^(1/(n:ℝ))) atTop (𝓝 l))
    (ha : 0 < a) (hl : a < l) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*a^n < f n := by
  obtain ⟨q,hq,hq'⟩ := exists_between hl
  filter_upwards [lim.eventually_const_lt hq',eventual_power_le ha hq 0 C,
    eventually_gt_atTop (0:ℕ)] with n h bound hn
  have p := pow_lt_pow_left₀ h (ha.trans hq).le hn.ne'
  rw [one_div,Real.rpow_inv_natCast_pow (hf n) hn.ne'] at p
  rw [pow_zero,mul_one] at bound
  exact bound.trans_lt p

variable {v : Z → ℝ}
  (hlim : ∀ z, Tendsto (fun n : ℕ =>
    (blockLoss {X z} {Y z} (d z) (r z) n)^(1/(n:ℝ))) atTop (𝓝 (v z)))

include hlim in
theorem pair_root_continuous : Continuous v := by
  have h (z : Z) : 0 ≤ v z ∧ ∀ n : ℕ, 0 < n →
      blockLoss {X z} {Y z} (d z) (r z) n ≤ 4 * (v z)^n := by
    obtain ⟨w,hw,hl,b⟩ := uniform_pair (hx z) (hy z) (d z) (r z)
    rw [tendsto_nhds_unique (hlim z) hl]
    exact ⟨hw,b⟩
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · intro z a ha
    rcases lt_or_ge a 0 with an|ap
    · exact Eventually.of_forall fun w => an.trans_le (h w).1
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    have nn (n : ℕ) := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
      (singleton_nonempty (X z)) (singleton_nonempty (Y z))
      (by simpa using hx z) (by simpa using hy z) (d z) (r z) n
    obtain ⟨n,hn,high⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (eventual_lower_multiple nn (hlim z) (ap.trans_lt hb) hb' 4)).exists
    have c := pair_block_continuous hx hy cx cy cd cr n
    filter_upwards [(c.tendsto z).eventually_const_lt high] with w hw
    refine hb.trans ?_
    by_contra! le
    exact (((h w).2 n hn |>.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h w).1 le n) (by norm_num : (0:ℝ) ≤ 4))).not_gt) hw
  · intro z a ha
    have cuts (w : Z) := pair_limit_lt_iff (hx w) (hy w) (d w) (r w) (hlim w) a
    obtain ⟨t,ht,low⟩ := (cuts z).mp ha
    have cx' := (spectral_power_continuous ht.1 (forall_mem_range.mpr hx)).comp_continuous
      cx (mem_range_self)
    have cy' := (spectral_power_continuous (sub_pos.mpr ht.2)
      (forall_mem_range.mpr hy)).comp_continuous cy (mem_range_self)
    have c : Continuous (fun w => Real.exp (t*d w+(1-t)*r w) *
        (matPosRpow (X w) t * matPosRpow (Y w) (1-t)).trace.re) :=
      (Real.continuous_exp.comp ((continuous_const.mul cd).add (continuous_const.mul cr))).mul
        (Complex.continuous_re.comp ((cx'.mul cy').matrix_trace))
    filter_upwards [(c.tendsto z).eventually_lt_const low] with w hw
    exact (cuts w).mpr ⟨t,ht,hw⟩

end QuantumSpectral

#print axioms QuantumSpectral.pair_block_continuous
#print axioms QuantumSpectral.eventual_lower_multiple
#print axioms QuantumSpectral.pair_root_continuous
