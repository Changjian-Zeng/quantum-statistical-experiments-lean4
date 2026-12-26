import TraceFamily
import Mathlib.Analysis.Complex.MeanValue

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {F : ℂ → Space d}

theorem disk_mean (ha : AnalyticOnNhd ℂ F (ball 0 1))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ t, F (r * fourier 1 t) ∂circleLaw) = F 0 := by
  have hd : DiffContOnCl ℂ F (ball 0 |r|) := by
    apply ha.differentiableOn.diffContOnCl_ball
    rw [abs_of_pos hr]
    exact closedBall_subset_ball hr'
  have circ (x : ℝ) : (r : ℂ) * fourier 1 (x : BoundaryCircle) =
      circleMap 0 r (2 * Real.pi * x) := by
    rw [fourier_coe_apply,circleMap,zero_add]
    push_cast
    congr 2
    ring
  change (∫ t : AddCircle (1:ℝ), F (r * fourier 1 t) ∂haarAddCircle) = _
  rw [integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.integral_preimage (1:ℝ) 0,zero_add,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [circ]
  rw [intervalIntegral.integral_comp_mul_left (fun y => F (circleMap 0 r y))
    Real.two_pi_pos.ne',mul_zero,mul_one]
  exact hd.circleAverage

def diskRealTrace (d : ℕ) : Space d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun X := X.trace.re
    map_add' := by intro X Y; simp [trace_add]
    map_smul' := by intro a X; simp [trace_smul] }

theorem unitary_trace_gap {U : Space d} (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ diskRealTrace d (1 - U) ∧ (diskRealTrace d (1 - U) = 0 → U = 1) := by
  have e : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have q : trace ((1 - U)ᴴ * (1 - U)) =
      trace (1 - U) + star (trace (1 - U)) := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,e,trace_sub (1 - U),trace_sub Uᴴ,← trace_conjTranspose]
    simp only [conjTranspose_sub,conjTranspose_one,trace_sub]
    abel
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (1 - U)).trace_nonneg).1
  rw [q,Complex.add_re,Complex.star_def,Complex.conj_re] at h
  change 0 ≤ (trace (1 - U)).re ∧ ((trace (1 - U)).re = 0 → U = 1)
  refine ⟨by linarith,fun hz => ?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [q,Complex.star_def]
  apply Complex.ext
  · rw [Complex.add_re,Complex.conj_re,hz,zero_add,Complex.zero_re]
  · rw [Complex.add_im,Complex.conj_im,add_neg_cancel,Complex.zero_im]

theorem unitary_average_identity {U : BoundaryCircle → Space d}
    (hi : Integrable U circleLaw) (hU : ∀ᵐ t ∂circleLaw, U t ∈ unitaryGroup (Fin d) ℂ)
    (h : (∫ t, U t ∂circleLaw) = 1) :
    ∀ᵐ t ∂circleLaw, U t = 1 := by
  let g := fun t => 1 - U t
  have hg : Integrable g circleLaw := (integrable_const _).sub hi
  have e : (∫ t, diskRealTrace d (g t) ∂circleLaw) = 0 := by
    rw [(diskRealTrace d).integral_comp_comm hg]
    unfold g
    rw [integral_sub (integrable_const _) hi,h]
    simp
  have hp : 0 ≤ᵐ[circleLaw] fun t => diskRealTrace d (g t) :=
    hU.mono fun _ ht => (unitary_trace_gap ht).1
  have zero := (integral_eq_zero_iff_of_nonneg_ae hp ((diskRealTrace d).integrable_comp hg)).mp e
  filter_upwards [hU,zero] with t ht he
  exact (unitary_trace_gap ht).2 he

theorem disk_unitary_limit (ha : AnalyticOnNhd ℂ F (ball 0 1))
    (hb : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ ≤ C) (h₀ : F 0 = 1)
    (hu : ∀ᵐ t ∂circleLaw, ∃ U ∈ unitaryGroup (Fin d) ℂ,
      Tendsto (fun r : ℝ => F (r * fourier 1 t)) (𝓝[<] 1) (𝓝 U)) :
    ∀ᵐ t ∂circleLaw, Tendsto (fun r : ℝ => F (r * fourier 1 t))
      (𝓝[<] 1) (𝓝 (1 : Space d)) := by
  obtain ⟨C,hC⟩ := hb
  let q (r : ℝ) := if 0 < r ∧ r < 1 then r else 1/2
  have hq (r : ℝ) : 0 < q r ∧ q r < 1 := by
    unfold q
    split
    · assumption
    · norm_num
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, q r = r := by
    filter_upwards [(lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr ht
    exact ite_eq_left ⟨hr,ht⟩
  let g (r : ℝ) (t : BoundaryCircle) := F (q r * fourier 1 t)
  let U (t : BoundaryCircle) :=
    limUnder (𝓝[<] (1:ℝ)) (fun r : ℝ => F (r * fourier 1 t))
  have hg (r : ℝ) (t : BoundaryCircle) : ‖(q r : ℂ) * fourier 1 t‖ < 1 := by
    rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (hq r).1]
    exact (hq r).2
  have hm (r : ℝ) : AEStronglyMeasurable (g r) circleLaw := by
    have c : Continuous (g r) := by
      rw [continuous_iff_continuousAt]
      intro t
      have ht : (q r : ℂ) * fourier 1 t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball,dist_zero_right]
        exact hg r t
      have hc : ContinuousAt (fun u : BoundaryCircle => (q r : ℂ) * fourier 1 u) t :=
        (continuous_const.mul (fourier (T := 1) 1).continuous).continuousAt
      exact (ha _ ht).continuousAt.comp (f := fun u : BoundaryCircle =>
        (q r : ℂ) * fourier 1 u) hc
    exact c.aestronglyMeasurable
  have valid : ∀ᵐ t ∂circleLaw, U t ∈ unitaryGroup (Fin d) ℂ ∧
      Tendsto (fun r => g r t) (𝓝[<] 1) (𝓝 (U t)) := by
    filter_upwards [hu] with t ht
    obtain ⟨V,hv,lim⟩ := ht
    have eq : U t = V := lim.limUnder_eq
    rw [eq]
    exact ⟨hv,lim.congr' (he.mono fun r hr => by simp only [g,hr])⟩
  have ht := valid.mono fun _ h => h.2
  have hi : Integrable U circleLaw := by
    refine (integrable_const C).mono'
      (aestronglyMeasurable_of_tendsto_ae _ hm ht) ?_
    filter_upwards [ht] with t h
    exact le_of_tendsto h.norm (Eventually.of_forall fun r => hC _ (hg r t))
  have t := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hm)
    (Eventually.of_forall fun r => ae_of_all _ fun u => hC _ (hg r u))
    (integrable_const C) ht
  have mean : (∫ t, U t ∂circleLaw) = 1 := by
    apply tendsto_nhds_unique t
    exact tendsto_const_nhds.congr (fun r =>
      ((disk_mean ha (hq r).1 (hq r).2).trans h₀).symm)
  have e := unitary_average_identity hi (valid.mono fun _ h => h.1) mean
  filter_upwards [hu,e] with t ht et
  obtain ⟨V,_,lim⟩ := ht
  rw [← et,show U t = V from lim.limUnder_eq]
  exact lim

end LieMemory
