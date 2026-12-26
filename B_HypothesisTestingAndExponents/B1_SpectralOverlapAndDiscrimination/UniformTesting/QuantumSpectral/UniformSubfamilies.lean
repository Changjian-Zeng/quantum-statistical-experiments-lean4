import QuantumSpectral.UniformRoots
import QuantumSpectral.UniformConvergence

/-! One accuracy threshold for all internally commuting subfamilies of two
compact PSD sets and for all weights in a bounded interval. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

private theorem polynomial_uniform_shift {B ε : ℝ} (hb : 0 < B) (he : 0 < ε)
    (C : ℝ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ B →
      C*((n:ℝ)+1)^D*u^n ≤ (u+ε)^n := by
  filter_upwards [eventual_power_le hb (lt_add_of_pos_right B he) D C] with n h u hu ub
  apply (mul_le_mul_iff_left₀ (pow_pos hb n)).mp
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hu _)).trans ?_
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) n

variable {m : ℕ} {S R : Set (Space m)}
    (ks : IsCompact S) (kr : IsCompact R)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
include ks kr hs hr

theorem uniform_subfamilies (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E ⊆ S, ∀ F ⊆ R, IsCompact E → IsCompact F →
      E.Nonempty → F.Nonempty →
      (∀ X ∈ E, ∀ Y ∈ E, X * Y = Y * X) →
      (∀ X ∈ F, ∀ Y ∈ F, X * Y = Y * X) →
      ∀ d ∈ Icc (-M) M, ∀ r ∈ Icc (-M) M, ∀ u : ℝ,
      Tendsto (fun k : ℕ => (blockLoss E F d r k)^(1/(k:ℝ))) atTop (𝓝 u) →
      (max 0 (u-ε))^n ≤ blockLoss E F d r n ∧
        blockLoss E F d r n ≤ (u+ε)^n := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp ks
  have : CompactSpace R := isCompact_iff_compactSpace.mp kr
  let Z := (S × R) × (↥(Icc (-M) M) × ↥(Icc (-M) M))
  let X := fun z : Z => z.1.1.val
  let Y := fun z : Z => z.1.2.val
  let D := fun z : Z => z.2.1.val
  let T := fun z : Z => z.2.2.val
  have cx : Continuous X := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have cy : Continuous Y := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have cd : Continuous D := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ct : Continuous T := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  obtain ⟨v,cv,uni,err⟩ := pair_roots_uniform (fun z => hs _ z.1.1.property)
    (fun z => hr _ z.1.2.property) cx cy cd ct
  obtain ⟨B,hB⟩ := (isCompact_range cv).bddAbove
  have bp : 0 < max 1 B := lt_max_of_lt_left one_pos
  filter_upwards [err ε he,polynomial_uniform_shift bp he 32 (2*m),
    eventually_gt_atTop (0:ℕ)] with n low high hn E es F fr ke kf ne nf ce cf d hd r hr' u hu
  have he' : ∀ X ∈ E, X.PosSemidef := fun A ha => hs _ (es ha)
  have hf' : ∀ X ∈ F, X.PosSemidef := fun A ha => hr _ (fr ha)
  obtain ⟨x,y,b,hpair,hfamily,top⟩ := uniform_hardest ke kf ne nf he' hf' ce cf d r
  let z : Z := ((⟨x.val,es x.property⟩,⟨y.val,fr y.property⟩),⟨d,hd⟩,⟨r,hr'⟩)
  have eq : v z = b := tendsto_nhds_unique (uni.tendsto_at z) hpair
  have bn : 0 ≤ b := ge_of_tendsto hfamily (Eventually.of_forall fun k =>
    Real.rpow_nonneg (blockLoss_nonneg_psd ke kf ne nf he' hf' d r k) _)
  rw [tendsto_nhds_unique hu hfamily]
  refine ⟨?_,(top n hn).trans (high b bn ?_)⟩
  · rw [← eq]
    exact (low z).1.trans (blockLoss_pair_le_psd ke kf ne nf he' hf' d r x y n)
  · exact le_max_of_le_right (eq.symm.le.trans (hB (mem_range_self z)))

/-- If the whole testing problem changes with the length, its diagonal
root and its frozen-parameter limit still have the same asymptotics. -/
theorem moving_subfamilies {M : ℝ} {E F : ℕ → Set (Space m)} {d r u : ℕ → ℝ}
    (es : ∀ n, E n ⊆ S) (fr : ∀ n, F n ⊆ R)
    (ke : ∀ n, IsCompact (E n)) (kf : ∀ n, IsCompact (F n))
    (ne : ∀ n, (E n).Nonempty) (nf : ∀ n, (F n).Nonempty)
    (ce : ∀ n, ∀ X ∈ E n, ∀ Y ∈ E n, X * Y = Y * X)
    (cf : ∀ n, ∀ X ∈ F n, ∀ Y ∈ F n, X * Y = Y * X)
    (hd : ∀ n, d n ∈ Icc (-M) M) (ht : ∀ n, r n ∈ Icc (-M) M)
    (hu : ∀ n, Tendsto (fun k : ℕ => (blockLoss (E n) (F n) (d n) (r n) k)^(1/(k:ℝ)))
      atTop (𝓝 (u n))) :
    let L := fun n : ℕ => (blockLoss (E n) (F n) (d n) (r n) n)^(1/(n:ℝ))
    Tendsto (fun n => L n - u n) atTop (𝓝 0) ∧
      ∀ a : ℝ, Tendsto L atTop (𝓝 a) ↔ Tendsto u atTop (𝓝 a) := by
  intro L
  have diff : Tendsto (fun n => L n - u n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [uniform_subfamilies ks kr hs hr M (half_pos he),eventually_gt_atTop (0:ℕ)]
      with n bound hn
    have h := bound _ (es n) _ (fr n) (ke n) (kf n) (ne n) (nf n) (ce n) (cf n)
      _ (hd n) _ (ht n) (u n) (hu n)
    have nn := blockLoss_nonneg_psd (ke n) (kf n) (ne n) (nf n)
      (fun _ h => hs _ (es n h)) (fun _ h => hr _ (fr n h)) (d n) (r n)
    have up : 0 ≤ u n := ge_of_tendsto (hu n)
      (Eventually.of_forall fun k => Real.rpow_nonneg (nn k) _)
    have bp : 0 ≤ max 0 (u n - ε/2) := le_max_left _ _
    have low := Real.rpow_le_rpow (pow_nonneg bp n) h.1 (by positivity : 0 ≤ (n:ℝ)⁻¹)
    have high := Real.rpow_le_rpow (nn n) h.2 (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast bp hn.ne'] at low
    rw [Real.pow_rpow_inv_natCast (add_nonneg up (half_pos he).le) hn.ne'] at high
    have h' := (le_max_right _ _).trans low
    rw [Real.dist_eq,sub_zero,abs_lt]
    dsimp only [L]
    rw [one_div]
    constructor <;> linarith
  refine ⟨diff,fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa only [sub_zero,sub_sub_cancel] using h.sub diff
  · simpa only [zero_add,sub_add_cancel] using diff.add h

end QuantumSpectral

#print axioms QuantumSpectral.uniform_subfamilies
#print axioms QuantumSpectral.moving_subfamilies
