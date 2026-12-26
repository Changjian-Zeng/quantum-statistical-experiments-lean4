import JumpLimit
import JumpRead
import OpenEdge

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter AddCircle Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace Topology ENNReal
variable {d : ℕ} {K : Set ℝ} {S R : LineData d} {w z : ℂ}

def LineData.endColumns (S : LineData d) :=
  jumpColumn (circleMultiplier_transpose d S.lpWeight)

theorem LineData.end_off (hs : ∀ u ∉ K, S.P u = 1) :
    ∀ᵐ t ∂circleLaw, fourier 1 t ∉ arcSupport K → S.forward t - (S.backward t)ᴴ = 0 := by
  filter_upwards [S.pair.jump_ae] with t ht he
  rw [ht,circleData_off hs t he,sub_self,zero_mul]

theorem continued_read (d : ℕ) (hk : IsCompact K) (hw : w ∉ arcSupport K) :
    ∃ L : (Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d,
      ∀ S : LineData d, (∀ u ∉ K, S.P u = 1) → continued S w = 1 + L S.endColumns := by
  obtain ⟨L,h⟩ := jump_read d (arcSupport_compact hk) hw
  refine ⟨L,fun S hs => ?_⟩
  rw [LineData.endColumns,h _ _ S.pair.jump_integrable (LineData.end_off hs) S.jump_ae_columns]
  rfl

theorem end_column_L1 (v : BoundarySpace (Fiber d)) :
    (∫ t, ‖v t‖ ∂circleLaw) ≤ ‖v‖ := by
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable v), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem continued_diff_bound (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    (hr : ∀ u ∉ K, R.P u = 1) (hz : z ∉ arcSupport K)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ t : BoundaryCircle, fourier 1 t ∈ arcSupport K →
      ‖(1 - fourier (-1) t * z)⁻¹‖ ≤ c) (i j : Fin d) :
    ‖(continued S z - continued R z) i j‖ ≤
      (c * ‖unitColumn i‖) * ‖S.endColumns j - R.endColumns j‖ := by
  let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  let v := S.endColumns j - R.endColumns j
  let k (t : BoundaryCircle) := (1 - fourier (-1) t * z)⁻¹
  let J (A : LineData d) (t : BoundaryCircle) := A.forward t - (A.backward t)ᴴ
  have h₁ := cauchyField_integrable S.pair.jump_integrable
    (arcSupport_compact hk) (LineData.end_off hs) hz
  have h₂ := cauchyField_integrable R.pair.jump_integrable
    (arcSupport_compact hk) (LineData.end_off hr) hz
  rw [continued,continued,add_sub_add_left_eq_sub,cauchyField,cauchyField,← integral_sub h₁ h₂]
  change ‖e (∫ t, k t • J S t - k t • J R t ∂circleLaw)‖ ≤ _
  have hi : Integrable (fun t => k t • J S t - k t • J R t) circleLaw := h₁.sub h₂
  rw [← e.integral_comp_comm hi]
  have hv := ((Lp.memLp v).integrable (by norm_num)).norm.const_mul (c * ‖unitColumn i‖)
  refine (norm_integral_le_of_norm_le hv ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (end_column_L1 v) (by positivity)
  filter_upwards [S.jump_ae_columns,R.jump_ae_columns,Lp.coeFn_sub (S.endColumns j) (R.endColumns j),
    LineData.end_off hs,LineData.end_off hr] with t a b he ht hu
  change ‖k t * J S t i j - k t * J R t i j‖ ≤ _
  rw [← mul_sub]
  by_cases ht' : fourier 1 t ∈ arcSupport K
  · have hs' : S.endColumns j t i = conj (J S t i j) :=
      congrArg (fun A : Space d => A i j) a
    have hr' : R.endColumns j t i = conj (J R t i j) :=
      congrArg (fun A : Space d => A i j) b
    have q : ‖J S t i j - J R t i j‖ = ‖⟪unitColumn i,v t⟫_ℂ‖ := by
      rw [column_inner]
      change v t = S.endColumns j t - R.endColumns j t at he
      rw [he, PiLp.sub_apply,hs',hr',← map_sub,Complex.norm_conj]
    rw [norm_mul,q,mul_assoc]
    exact mul_le_mul (hb t ht') (norm_inner_le_norm _ _) (norm_nonneg _) hc
  · have m : J S t = 0 := ht ht'
    have n : J R t = 0 := hu ht'
    rw [m,n,sub_self,mul_zero,norm_zero]
    positivity

theorem continued_tendsto {S : ℕ → LineData d}
    (hk : IsCompact K) (hs : ∀ n u, u ∉ K → (S n).P u = 1)
    (hr : ∀ u ∉ K, R.P u = 1) (h : Tendsto (fun n => (S n).lpWeight) atTop (𝓝 R.lpWeight))
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 w)) (hw : w ∉ arcSupport K) :
    Tendsto (fun n => continued (S n) (z n)) atTop (𝓝 (continued R w)) := by
  obtain ⟨r,hr',hb⟩ := cauchy_kernel_bound (arcSupport_compact hk) hw
  have hj : Tendsto (fun n => (S n).endColumns) atTop (𝓝 R.endColumns) :=
    jumpColumn_tendsto R h
  have he : Tendsto (fun n => fun i j => (continued (S n) (z n) - continued R (z n)) i j)
      atTop (𝓝 (fun _ _ => (0 : ℂ))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp hj j)).const_mul
      (r⁻¹ * ‖unitColumn i‖)
    rw [mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hz.eventually (ball_mem_nhds w hr'),
      hz.eventually ((arcSupport_compact hk).isClosed.isOpen_compl.mem_nhds hw)] with n hn ho
    exact continued_diff_bound hk (hs n) hr ho (inv_nonneg.mpr hr'.le)
      (fun t ht => (hb (z n) hn t ht).2) i j
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have hm : Tendsto (fun n => continued (S n) (z n) - continued R (z n)) atTop (𝓝 0) :=
    (M.continuous.tendsto _).comp he
  have hh := (continued_analytic hk hr hw).continuousAt.tendsto.comp hz
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hm.add hh

end LieMemory
