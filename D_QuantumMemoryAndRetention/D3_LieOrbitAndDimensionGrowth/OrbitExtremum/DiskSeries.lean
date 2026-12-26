import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open AddCircle MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace LieMemory

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "μ" => (@haarAddCircle 1 inferInstance)

noncomputable def diskSeries (f : 𝕋 → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, fourierCoeff f (n : ℤ) * z ^ n

theorem disk_coefficient_bound {f : 𝕋 → ℂ} (hf : Integrable f μ) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂μ := by
  unfold fourierCoeff
  refine norm_integral_le_of_norm_le hf.norm (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, le_refl]

theorem diskSeries_summable {f : 𝕋 → ℂ} (hf : Integrable f μ)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n : ℕ => fourierCoeff f (n : ℤ) * z ^ n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (∫ t, ‖f t‖ ∂μ))
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (disk_coefficient_bound hf _) (by positivity)

theorem diskSeries_analytic {f : 𝕋 → ℂ} (hf : Integrable f μ) :
    AnalyticOnNhd ℂ (diskSeries f) (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have h : DifferentiableOn ℂ (diskSeries f) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (n : ℕ) (w : ℂ) => fourierCoeff f (n : ℤ) * w ^ n)
      ((summable_geometric_of_lt_one ((norm_nonneg z).trans hzr.le) hr).mul_left
        (∫ t, ‖f t‖ ∂μ)) (fun _ => by fun_prop) Metric.isOpen_ball
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul (disk_coefficient_bound hf _) (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
      (by positivity) ((norm_nonneg _).trans (disk_coefficient_bound hf n))
  exact h.analyticOnNhd Metric.isOpen_ball z (by rwa [Metric.mem_ball, dist_zero_right])

theorem diskSeries_zero (f : 𝕋 → ℂ) : diskSeries f 0 = ∫ t, f t ∂μ := by
  unfold diskSeries
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]
  simp only [pow_zero, mul_one, Nat.cast_zero, fourierCoeff, neg_zero, fourier_zero, one_smul]

theorem disk_fourier_pow (k : ℤ) (n : ℕ) (t : 𝕋) :
    fourier ((n : ℤ) * k) t = fourier k t ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, fourier_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, fourier_add, ih, pow_succ]

theorem disk_factor_ne {z : ℂ} (hz : ‖z‖ < 1) (k : ℤ) (t : 𝕋) :
    1 - fourier k t * z ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  have H := congrArg norm h
  rw [norm_one, norm_mul, fourier_apply, Circle.norm_coe, one_mul] at H
  exact hz.ne H.symm

theorem disk_cauchy_integrable {f : 𝕋 → ℂ} (hf : Integrable f μ)
    {z : ℂ} (hz : ‖z‖ < 1) (k : ℤ) :
    Integrable (fun t => (1 - fourier k t * z)⁻¹ * f t) μ := by
  let g : C(𝕋, ℂ) :=
    ⟨fun t => (1 - fourier k t * z)⁻¹,
      (continuous_const.sub ((fourier k).continuous.mul continuous_const)).inv₀
        (disk_factor_ne hz k)⟩
  exact hf.bdd_mul (f := fun t => g t) (c := ‖g‖) g.continuous.aestronglyMeasurable
    (ae_of_all _ g.norm_coe_le_norm)

theorem disk_cauchy_integral {f : 𝕋 → ℂ} (hf : Integrable f μ)
    {z : ℂ} (hz : ‖z‖ < 1) (k : ℤ) :
    (∫ t, (1 - fourier k t * z)⁻¹ * f t ∂μ) =
      ∑' n : ℕ, (∫ t, fourier ((n : ℤ) * k) t * f t ∂μ) * z ^ n := by
  let u (n : ℕ) (t : 𝕋) := (fourier ((n : ℤ) * k) t * f t) * z ^ n
  have hi (n : ℕ) : Integrable (u n) μ := by
    have h := hf.fourier_smul ((n : ℤ) * k)
    simpa only [u, smul_eq_mul] using h.mul_const (z ^ n)
  have hs : Summable (fun n => ∫ t, ‖u n t‖ ∂μ) := by
    simp only [u, norm_mul, norm_pow, fourier_apply, Circle.norm_coe, one_mul,
      integral_mul_const]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left _
  have H (t : 𝕋) : (∑' n, u n t) = (1 - fourier k t * z)⁻¹ * f t := by
    have h : ‖fourier k t * z‖ < 1 := by
      rwa [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    rw [← ((hasSum_geometric_of_norm_lt_one h).mul_right (f t)).tsum_eq]
    apply tsum_congr
    intro n
    simp only [u, disk_fourier_pow, mul_pow]
    ring
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [H] at h
  simpa only [u, integral_mul_const] using h.symm


noncomputable def diskKernel (z : ℂ) (t : 𝕋) : ℂ :=
  (1 - fourier (-1) t * z)⁻¹ + (1 - fourier 1 t * conj z)⁻¹ - 1

theorem disk_positive_kernel {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w)⁻¹ + conj ((1 - w)⁻¹) - 1‖ = ((1 - w)⁻¹ + conj ((1 - w)⁻¹) - 1).re := by
  let u := (1 - w)⁻¹ + conj ((1 - w)⁻¹) - 1
  have hreal : (u.re : ℂ) = u := by
    apply Complex.conj_eq_iff_re.mp
    simp only [u, map_sub, map_add, map_one, starRingEnd_self_apply]
    rw [add_comm]
  have hpos : 0 < Complex.normSq (1 - w) := by
    refine Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_)
    intro he
    rw [← he, norm_one] at hw
    exact lt_irrefl _ hw
  have hbound : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hn : 0 ≤ u.re := by
    simp only [u, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.inv_re,
      Complex.one_re]
    rw [← add_div, sub_nonneg, le_div_iff₀ hpos, Complex.normSq_sub, Complex.normSq_one,
      one_mul, one_mul, Complex.conj_re]
    linarith
  exact (congrArg norm hreal.symm).trans (Complex.norm_of_nonneg hn)

theorem diskKernel_norm {z : ℂ} (hz : ‖z‖ < 1) (t : 𝕋) :
    ‖diskKernel z t‖ = (diskKernel z t).re := by
  have h : ‖fourier (-1) t * z‖ < 1 := by
    rwa [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  simpa only [diskKernel, map_inv₀, map_sub, map_one, map_mul, ← fourier_neg, neg_neg] using
    disk_positive_kernel h

theorem diskSeries_cauchy {f : 𝕋 → ℂ} (hf : Integrable f μ) {z : ℂ} (hz : ‖z‖ < 1) :
    diskSeries f z = ∫ t, (1 - fourier (-1) t * z)⁻¹ * f t ∂μ := by
  rw [disk_cauchy_integral hf hz]
  simp only [diskSeries, fourierCoeff, smul_eq_mul, mul_neg_one]

theorem diskSeries_poisson {f : 𝕋 → ℂ} (hf : Integrable f μ)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    diskSeries f z = ∫ t, diskKernel z t * f t ∂μ := by
  have hc : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
  have h : (∫ t, (1 - fourier 1 t * conj z)⁻¹ * f t ∂μ) = ∫ t, f t ∂μ := by
    rw [disk_cauchy_integral hf hc]
    simp only [mul_one]
    rw [tsum_eq_single 0]
    · simp only [Nat.cast_zero, fourier_zero, one_mul, pow_zero, mul_one]
    · intro n hn
      rw [hp _ (by exact_mod_cast Nat.pos_of_ne_zero hn), zero_mul]
  have hm := disk_cauchy_integrable hf hz (-1)
  have ht := disk_cauchy_integrable hf hc 1
  simp only [diskKernel, sub_mul, add_mul, one_mul]
  have hs := hm.add ht
  simp only [Pi.add_def] at hs
  rw [integral_sub hs hf, integral_add hm ht, h, add_sub_cancel_right]
  exact diskSeries_cauchy hf hz

theorem diskKernel_mass {z : ℂ} (hz : ‖z‖ < 1) : (∫ t, diskKernel z t ∂μ) = 1 := by
  let f : 𝕋 → ℂ := fun _ => 1
  have hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0 := by
    intro n hn
    simp only [f, mul_one]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn.ne' zero_lt_one)
  have h := diskSeries_poisson (f := f) (integrable_const _) hp hz
  simp only [diskSeries, f, fourierCoeff_const, mul_one] at h
  rw [← h, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

theorem diskKernel_integrable {z : ℂ} (hz : ‖z‖ < 1) : Integrable (diskKernel z) μ := by
  have hc : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
  have hm := disk_cauchy_integrable (f := fun _ => 1) (integrable_const _) hz (-1)
  have ht := disk_cauchy_integrable (f := fun _ => 1) (integrable_const _) hc 1
  unfold diskKernel
  simpa only [mul_one, Pi.add_def, Pi.sub_def] using
    (hm.add ht).sub (integrable_const 1)

theorem diskSeries_bound {f : 𝕋 → ℂ} {b : ℝ}
    (hf : Integrable f μ) (hb : ∀ᵐ t ∂μ, ‖f t‖ ≤ b)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖diskSeries f z‖ ≤ b := by
  rw [diskSeries_poisson hf hp hz]
  have h := diskKernel_integrable hz
  calc
    _ ≤ (∫ t, ‖diskKernel z t‖ * b ∂μ) := by
      refine norm_integral_le_of_norm_le (h.norm.mul_const b) ?_
      filter_upwards [hb] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = b := by
      simp_rw [diskKernel_norm hz, ← RCLike.re_to_complex]
      rw [integral_mul_const, integral_re h, diskKernel_mass hz]
      simp

theorem diskSeries_uniform {f : 𝕋 → ℂ} (hf : Integrable f μ)
    {r : ℝ} (h₀ : 0 ≤ r) (hr : r < 1) :
    TendstoUniformlyOn (fun N (z : ℂ) =>
      ∑ n ∈ Finset.range N, fourierCoeff f (n : ℤ) * z ^ n)
        (diskSeries f) atTop (Metric.closedBall 0 r) := by
  apply tendstoUniformlyOn_tsum_nat
    (f := fun (n : ℕ) (w : ℂ) => fourierCoeff f (n : ℤ) * w ^ n)
    ((summable_geometric_of_lt_one h₀ hr).mul_left (∫ t, ‖f t‖ ∂μ))
  intro n w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  rw [norm_mul, norm_pow]
  exact mul_le_mul (disk_coefficient_bound hf _) (pow_le_pow_left₀ (norm_nonneg _) hw _)
    (by positivity) ((norm_nonneg _).trans (disk_coefficient_bound hf n))

end LieMemory
