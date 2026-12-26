import QuantumSpectral.UniformCriterion
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}
variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
include kx ky hx hy


/-- A failure requires a strict exponential separation on arbitrarily large
blocks. The same upper estimate holds for every single pair, simultaneously. -/
theorem strict_gap_iff :
    (¬ ∀ o r, compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ↔
    ∃ d r a b : ℝ, 0 < a ∧ a < b ∧
      (∀ n : ℕ, 0 < n → ∀ i j, blockLoss {X i} {Y j} d r n ≤ 4 * a^n) ∧
      ∃ᶠ n : ℕ in atTop, b^n ≤ blockLoss (range X) (range Y) d r n := by
  rw [uniform_hardest_iff kx ky hx hy]
  have sx := range_nonempty X
  have sy := range_nonempty Y
  have ax := forall_mem_range.mpr hx
  have ay := forall_mem_range.mpr hy
  constructor
  · intro h
    contrapose! h
    intro d r
    choose w h0 hw up using fun (a : range X) (b : range Y) =>
      uniform_pair (ax _ a.property) (ay _ b.property) d r
    obtain ⟨x,y,hm⟩ := uniform_max_psd kx ky sx sy ax ay d r w hw
    obtain ⟨i,hi⟩ := x.property
    obtain ⟨j,hj⟩ := y.property
    refine ⟨i,j,w x y,by rw [hi,hj]; exact hw x y,tendsto_order.2 ⟨?_,?_⟩⟩
    · intro b hb
      filter_upwards [(hw x y).eventually_const_lt hb] with n hn
      exact hn.trans_le (blockRoot_pair_le_psd kx ky sx sy ax ay d r x y n)
    intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    have pa := (h0 x y).trans_lt ha
    have u (n : ℕ) (hn : 0 < n) (i j) : blockLoss {X i} {Y j} d r n ≤ 4*a^n := by
      let c : range X := ⟨_,mem_range_self i⟩
      let e : range Y := ⟨_,mem_range_self j⟩
      exact (up c e n hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (h0 c e)
          ((pair_root_le_sup_psd kx ky sx sy ax ay d r w hw c e).trans (hm.trans_le ha.le)) n)
        (by norm_num))
    have ub := h d r a b pa hab u
    filter_upwards [ub, eventually_gt_atTop (0:ℕ)] with n hn hp
    rw [one_div]
    have nn := blockLoss_nonneg_psd kx ky sx sy ax ay d r n
    apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg nn _) (pa.trans hab).le hp.ne').mp
    rwa [Real.rpow_inv_natCast_pow nn hp.ne']
  · rintro ⟨d,r,a,b,pa,ab,up,big⟩ all
    obtain ⟨i,j,v,h,k⟩ := all d r
    obtain ⟨c,ac,cb⟩ := exists_between ab
    have pc := pa.trans ac
    have vc : v ≤ c := by
      apply le_of_tendsto h
      filter_upwards [eventually_gt_atTop (0:ℕ), eventual_power_le pa ac 0 4] with n hn p
      rw [pow_zero,mul_one] at p
      have nn := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
        (singleton_nonempty (X i)) (singleton_nonempty (Y j))
        (by simpa using hx i) (by simpa using hy j) d r n
      rw [one_div]
      exact (Real.rpow_le_rpow nn ((up n hn i j).trans p)
        (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq (Real.pow_rpow_inv_natCast pc.le hn.ne')
    obtain ⟨n,bn,kn,hn⟩ := (big.and_eventually
      ((k.eventually_lt_const (vc.trans_lt cb)).and (eventually_gt_atTop (0:ℕ)))).exists
    rw [one_div] at kn
    exact kn.not_ge ((Real.pow_rpow_inv_natCast (pa.trans ab).le hn.ne').symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg (pa.trans ab).le n) bn (by positivity)))

end QuantumSpectral

#print axioms QuantumSpectral.strict_gap_iff
