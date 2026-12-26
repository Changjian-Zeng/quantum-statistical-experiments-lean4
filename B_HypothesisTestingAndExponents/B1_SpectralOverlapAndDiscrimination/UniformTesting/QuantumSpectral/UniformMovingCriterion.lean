import QuantumSpectral.UniformRationalGap
import QuantumSpectral.UniformParameters
import QuantumSpectral.UniformConvergence

/-! A uniform finite-length criterion for equality with the worst pair. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
include kx ky hx hy

/-- The length threshold is uniform in the tilts. The comparison pair may
be chosen after the length and both tilts. Neither family has to commute. -/
theorem uniform_moving_criterion :
    (∀ o r, compactRate X Y o r = ⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ↔
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc (-M) M, ∀ r ∈ Icc (-M) M,
      ∃ i j, (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ)) ≤
        (blockLoss {X i} {Y j} d r n)^(1/(n:ℝ)) + ε := by
  have sx := range_nonempty X
  have sy := range_nonempty Y
  have ax := forall_mem_range.mpr hx
  have ay := forall_mem_range.mpr hy
  constructor
  · intro eq M ε he
    have powers := (uniform_hardest_iff kx ky hx hy).mp eq
    choose i j v hp hf using powers
    let W := ↥(Icc (-M) M) × ↥(Icc (-M) M)
    let D := fun w : W => w.1.val
    let T := fun w : W => w.2.val
    have cd : Continuous D := continuous_subtype_val.comp continuous_fst
    have ct : Continuous T := continuous_subtype_val.comp continuous_snd
    have family := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
      (compact_weights_of_pointwise kx ky sx sy ax ay cd ct
        (v := fun w => v (D w) (T w)) (fun w => hf _ _)).2
    have : CompactSpace (range X) := isCompact_iff_compactSpace.mp kx
    have : CompactSpace (range Y) := isCompact_iff_compactSpace.mp ky
    let Z := (range X × range Y) × W
    have cx : Continuous (fun z : Z => z.1.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have cy : Continuous (fun z : Z => z.1.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    obtain ⟨f,_,pair,_⟩ := pair_roots_uniform (fun z => ax _ z.1.1.property)
      (fun z => ay _ z.1.2.property) cx cy (cd.comp continuous_snd) (ct.comp continuous_snd)
    filter_upwards [Metric.tendstoUniformly_iff.mp family _ (half_pos he),
      Metric.tendstoUniformly_iff.mp pair _ (half_pos he)] with n h₁ h₂ d hd r hr
    refine ⟨i d r,j d r,?_⟩
    let w : W := (⟨d,hd⟩,⟨r,hr⟩)
    let z : Z := ((⟨X (i d r),mem_range_self _⟩,⟨Y (j d r),mem_range_self _⟩),w)
    have e : f z = v d r := tendsto_nhds_unique (pair.tendsto_at z) (hp d r)
    have l : dist (v d r) ((blockLoss (range X) (range Y) d r n)^(1/(n:ℝ))) < ε/2 := h₁ w
    have b : dist (f z) ((blockLoss {X (i d r)} {Y (j d r)} d r n)^(1/(n:ℝ))) < ε/2 := h₂ z
    rw [e,Real.dist_eq,abs_lt] at b
    rw [Real.dist_eq,abs_lt] at l
    linarith
  · intro near
    by_contra bad
    obtain ⟨q,a,b,ha,ab,up,big⟩ := (rational_gap_iff kx ky hx hy).mp bad
    have h := near |(q:ℝ)| (((b:ℝ)-a)/2) (half_pos (sub_pos.mpr ab))
    obtain ⟨n,hn,u,k,hn'⟩ := (big.and_eventually
      (up.and (h.and (eventually_gt_atTop (0:ℕ))))).exists
    obtain ⟨i,j,ij⟩ := k q ⟨neg_abs_le _,le_abs_self _⟩ 0
      ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
    have nn := blockLoss_nonneg_psd isCompact_singleton isCompact_singleton
      (singleton_nonempty (X i)) (singleton_nonempty (Y j))
      (by simpa using hx i) (by simpa using hy j) q 0 n
    have high := Real.rpow_le_rpow nn (u i j) (by positivity : 0 ≤ (n:ℝ)⁻¹)
    have low := Real.rpow_le_rpow (pow_nonneg (ha.trans ab).le _) hn
      (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast ha.le hn'.ne'] at high
    rw [Real.pow_rpow_inv_natCast (ha.trans ab).le hn'.ne'] at low
    rw [one_div] at ij
    linarith only [high,low,ij,ab]

end QuantumSpectral

#print axioms QuantumSpectral.uniform_moving_criterion
