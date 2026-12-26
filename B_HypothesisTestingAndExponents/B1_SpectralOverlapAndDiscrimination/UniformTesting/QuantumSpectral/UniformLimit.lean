import QuantumSpectral.SliceUpper

/-! Passing from single pairs to a uniform family root with a polynomial loss. -/
namespace QuantumSpectral
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S T : Set (Space m)}
  (ks : IsCompact S) (kt : IsCompact T) (ns : S.Nonempty) (nt : T.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (ht : ∀ Y ∈ T, Y.PosSemidef) (d r : ℝ)
include ks kt ns nt hs ht

theorem blockLoss_restrict_psd {U V : Set (Space m)} (us : U ⊆ S) (vt : V ⊆ T)
    (nu : U.Nonempty) (nv : V.Nonempty) (n : ℕ) :
    blockLoss U V d r n ≤ blockLoss S T d r n := by
  obtain ⟨E,hE,he⟩ := block_optimal_psd ks kt ns nt hs ht d r n
  have pu : IsPositiveFamily (blockRows U d n) := by
    rw [← left_root_psd U (fun X hX => hs X (us hX))]
    exact positive_left _ _
  have pv : IsPositiveFamily (blockRows V r n) := by
    rw [← right_root_psd V (fun Y hY => ht Y (vt hY))]
    exact positive_right _ _
  exact Allows.loss_le pu pv (nu.image _) (nv.image _)
    ⟨E,hE,fun H hH G hG => he H (image_mono us hH) G (image_mono vt hG)⟩

theorem blockLoss_pair_le_psd (x : S) (y : T) (n : ℕ) :
    blockLoss {x.val} {y.val} d r n ≤ blockLoss S T d r n :=
  blockLoss_restrict_psd ks kt ns nt hs ht d r (singleton_subset_iff.mpr x.property)
    (singleton_subset_iff.mpr y.property) (singleton_nonempty _) (singleton_nonempty _) n

theorem blockRoot_pair_le_psd (x : S) (y : T) (n : ℕ) :
    (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ)) ≤ (blockLoss S T d r n)^(1/(n:ℝ)) :=
  Real.rpow_le_rpow (blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty _) (singleton_nonempty _) (by simpa using hs x.val x.property)
    (by simpa using ht y.val y.property) d r n)
    (blockLoss_pair_le_psd ks kt ns nt hs ht d r x y n) (by positivity)

variable (v : ↥S → ↥T → ℝ)
  (hv : ∀ x y, 0 ≤ v x y)
  (hlim : ∀ x y, Tendsto (fun n : ℕ => (blockLoss {x.val} {y.val} d r n)^(1/(n:ℝ)))
    atTop (𝓝 (v x y)))

include hlim in
theorem pair_roots_bounded :
    ∃ b : ℝ, ∀ x y, v x y ≤ b := by
  obtain ⟨b,hb⟩ := rootBound_psd ks kt ns nt hs ht d r
  refine ⟨b,fun x y => le_of_tendsto (hlim x y) ?_⟩
  exact (eventually_map.mp hb).mono fun n hn => (blockRoot_pair_le_psd ks kt ns nt hs ht d r x y n).trans hn

include hlim in
theorem pair_root_le_sup_psd (x : S) (y : T) :
    v x y ≤ ⨆ a, ⨆ b, v a b := by
  have := nt.to_subtype
  obtain ⟨u,hu⟩ := pair_roots_bounded ks kt ns nt hs ht d r v hlim
  have bound (a : S) : BddAbove (range (v a)) := by
    refine ⟨u,?_⟩
    rintro _ ⟨b,rfl⟩
    exact hu a b
  have top : BddAbove (range fun a => ⨆ b, v a b) := by
    refine ⟨u,?_⟩
    rintro _ ⟨a,rfl⟩
    exact ciSup_le (hu a)
  exact (le_ciSup (bound x) y).trans (le_ciSup top x)

/- No continuity of the pair limit is needed. Only the upper estimate can
choose the pair as a function of the block length. -/
include hv hlim in
theorem uniform_polynomial_limit_psd {C : ℝ} (hc : 0 ≤ C) (D : ℕ)
    (hcover : ∀ n : ℕ, 0 < n → ∃ x y,
      blockLoss S T d r n ≤ C * ((n:ℝ)+1)^D * (v x y)^n) :
    Tendsto (fun n : ℕ => (blockLoss S T d r n)^(1/(n:ℝ)))
      atTop (𝓝 (⨆ x, ⨆ y, v x y)) := by
  have := ns.to_subtype
  have := nt.to_subtype
  have major := pair_root_le_sup_psd ks kt ns nt hs ht d r v hlim
  have pos : 0 ≤ ⨆ x, ⨆ y, v x y :=
    (hv ns.to_subtype.some nt.to_subtype.some).trans (major _ _)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup hx
    filter_upwards [(hlim x y).eventually_const_lt hy] with n hn
    exact hn.trans_le (blockRoot_pair_le_psd ks kt ns nt hs ht d r x y n)
  · intro b hb
    obtain ⟨u,hu,hu'⟩ := exists_between hb
    obtain ⟨q,hq,hq'⟩ := exists_between hu
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventual_power_le (pos.trans_lt hq) hq' D C]
      with n hn bound
    obtain ⟨x,y,hxy⟩ := hcover n hn
    have h : blockLoss S T d r n ≤ u^n :=
      hxy.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hv x y) ((major x y).trans hq.le) n)
        (by positivity : 0 ≤ C * ((n:ℝ)+1)^D)).trans bound)
    have hh := Real.rpow_le_rpow (blockLoss_nonneg_psd ks kt ns nt hs ht d r n)
      h (by positivity : 0 ≤ 1/(n:ℝ))
    rw [one_div,Real.pow_rpow_inv_natCast (pos.trans hu.le) hn.ne'] at hh
    rw [one_div]
    exact hh.trans_lt hu'

include hv hlim in
theorem uniform_limit_psd
    (hcover : ∀ n : ℕ, 0 < n → ∃ x y,
      blockLoss S T d r n ≤ 64 * ((n:ℝ)+1)^(2*m) * (v x y)^n) :
    Tendsto (fun n : ℕ => (blockLoss S T d r n)^(1/(n:ℝ)))
      atTop (𝓝 (⨆ x, ⨆ y, v x y)) :=
  uniform_polynomial_limit_psd ks kt ns nt hs ht d r v hv hlim (by norm_num) (2*m) hcover

end QuantumSpectral

#print axioms QuantumSpectral.blockLoss_restrict_psd
#print axioms QuantumSpectral.blockLoss_pair_le_psd
#print axioms QuantumSpectral.blockRoot_pair_le_psd
#print axioms QuantumSpectral.pair_roots_bounded
#print axioms QuantumSpectral.pair_root_le_sup_psd
#print axioms QuantumSpectral.uniform_polynomial_limit_psd
#print axioms QuantumSpectral.uniform_limit_psd
