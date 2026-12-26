import QuantumSpectral.UniformRational

/-! From a countable set of cuts to continuous, locally uniform convergence. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

private theorem weight_squeeze {I : Type} {p : Filter I} {a b f g : I → ℝ} {d r u : ℝ}
    (ha : Tendsto a p (𝓝 d)) (hb : Tendsto b p (𝓝 r)) (hf : Tendsto f p (𝓝 u))
    (low : ∀ᶠ i in p, f i ≤ Real.exp (max (d-a i) (r-b i)) * g i)
    (high : ∀ᶠ i in p, g i ≤ Real.exp (max (a i-d) (b i-r)) * f i) :
    Tendsto g p (𝓝 u) := by
  have up := (((ha.sub_const d).max (hb.sub_const r)).rexp).mul hf
  have lo := hf.div (((ha.const_sub d).max (hb.const_sub r)).rexp) (Real.exp_pos _).ne'
  simp only [sub_self,max_self,Real.exp_zero,one_mul,div_one] at up lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ high
  exact low.mono fun i hi => (div_le_iff₀' (Real.exp_pos _)).mpr hi

variable {m : ℕ} {S R : Set (Space m)}
    (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
include ks kr ns nr hs hr

theorem compact_weights_of_pointwise {Z : Type} [TopologicalSpace Z]
    {d r v : Z → ℝ} (cd : Continuous d) (cr : Continuous r)
    (h : ∀ z, Tendsto (fun n : ℕ =>
      (blockLoss S R (d z) (r z) n)^(1/(n:ℝ))) atTop (𝓝 (v z))) :
    Continuous v ∧ TendstoLocallyUniformly
      (fun (n : ℕ) z => (blockLoss S R (d z) (r z) n)^(1/(n:ℝ))) v atTop := by
  have cv : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro z
    exact weight_squeeze (cd.tendsto z) (cr.tendsto z) (tendsto_const_nhds (x := v z))
      (Eventually.of_forall fun w => root_limits_bound ks kr ns nr hs hr (h w) (h z))
      (Eventually.of_forall fun w => root_limits_bound ks kr ns nr hs hr (h z) (h w))
  refine ⟨cv,tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_⟩
  have a : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 z) atTop := tendsto_fst
  have b : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  refine Tendsto.mono_right ?_ (nhds_le_uniformity (v z))
  refine ((cv.tendsto z).comp b).prodMk_nhds ?_
  refine weight_squeeze ((cd.tendsto z).comp b) ((cr.tendsto z).comp b) ((h z).comp a) ?_ ?_
  · filter_upwards [a.eventually (eventually_gt_atTop (0:ℕ))] with w hw
    exact root_weights_bound ks kr ns nr hs hr (d w.2) (r w.2) (d z) (r z) w.1 hw
  · filter_upwards [a.eventually (eventually_gt_atTop (0:ℕ))] with w hw
    exact root_weights_bound ks kr ns nr hs hr (d z) (r z) (d w.2) (r w.2) w.1 hw

theorem rational_uniform_iff :
    (∀ q : ℚ, ∃ u : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R q 0 n)^(1/(n:ℝ))) atTop (𝓝 u)) ↔
    ∃ v : ℝ × ℝ → ℝ, Continuous v ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun (n : ℕ) z =>
        (blockLoss S R z.1 z.2 n)^(1/(n:ℝ))) v atTop K := by
  rw [rational_root_criterion ks kr ns nr hs hr]
  constructor
  · intro h
    choose u hu using h
    let v := fun z : ℝ × ℝ => u z.1 z.2
    obtain ⟨cv,uni⟩ := compact_weights_of_pointwise ks kr ns nr hs hr
      (v := v) continuous_fst continuous_snd (fun z => hu z.1 z.2)
    exact ⟨v,cv,fun K hK =>
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        uni.tendstoLocallyUniformlyOn⟩
  · rintro ⟨v,_,uni⟩ d r
    have lim := (uni {(d,r)} isCompact_singleton).tendsto_at
      (show (d,r) ∈ ({(d,r)} : Set (ℝ × ℝ)) from rfl)
    exact ⟨v (d,r),lim⟩

end QuantumSpectral

#print axioms QuantumSpectral.compact_weights_of_pointwise
#print axioms QuantumSpectral.rational_uniform_iff
