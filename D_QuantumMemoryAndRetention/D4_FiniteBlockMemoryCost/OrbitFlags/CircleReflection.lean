import CompleteReturn
import DiskSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate
local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @AddCircle.haarAddCircle 1 inferInstance
variable {f : 𝕋 → ℂ} {b : ℝ}

def mirrorPoint (t : 𝕋) : 𝕋 := ((1/2:ℝ) : 𝕋) - t

def mirrorScalar (f : 𝕋 → ℂ) (t : 𝕋) : ℂ := conj (f (mirrorPoint t))

theorem mirror_preserving : MeasurePreserving mirrorPoint μ μ :=
  Measure.measurePreserving_sub_left μ ((1/2:ℝ) : 𝕋)

theorem mirror_involution (t : 𝕋) : mirrorPoint (mirrorPoint t) = t := by
  unfold mirrorPoint
  rw [sub_sub_cancel]

theorem mirror_scalar_involution (f : 𝕋 → ℂ) : mirrorScalar (mirrorScalar f) = f := by
  funext t
  rw [mirrorScalar,mirrorScalar,mirror_involution,starRingEnd_self_apply]

theorem mirror_integral (f : 𝕋 → ℂ) : (∫ t, f (mirrorPoint t) ∂μ) = ∫ t, f t ∂μ :=
  mirror_preserving.integral_comp (MeasurableEquiv.subLeft ((1/2:ℝ) : 𝕋)).measurableEmbedding f

theorem mirror_integrable (hf : Integrable f μ) : Integrable (mirrorScalar f) μ := by
  have h := mirror_preserving.integrable_comp_of_integrable hf
  refine h.mono (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  filter_upwards with t
  exact (Complex.norm_conj _).le

theorem mirror_bound (hb : ∀ᵐ t ∂μ, ‖f t‖ ≤ b) :
    ∀ᵐ t ∂μ, ‖mirrorScalar f t‖ ≤ b := by
  filter_upwards [mirror_preserving.quasiMeasurePreserving.ae hb] with t ht
  rw [mirrorScalar,Complex.norm_conj]
  exact ht

theorem mirror_fourier (k : ℤ) (t : 𝕋) :
    fourier k (mirrorPoint t) = fourier k ((1/2:ℝ) : 𝕋) * conj (fourier k t) := by
  rw [mirrorPoint,fourier_apply,zsmul_sub,sub_eq_add_neg,toCircle_add,
    Circle.coe_mul,toCircle_neg,Circle.coe_inv_eq_conj]
  rfl

theorem mirror_half : fourier 1 ((1/2:ℝ) : 𝕋) = -1 := by
  rw [fourier_coe_apply,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem mirror_character (t : 𝕋) :
    fourier 1 (mirrorPoint t) = -conj (fourier 1 t) := by
  rw [mirror_fourier,mirror_half,neg_one_mul]

theorem mirror_moment (f : 𝕋 → ℂ) (k : ℤ) :
    (∫ t, fourier k t * mirrorScalar f t ∂μ) =
      fourier k ((1/2:ℝ) : 𝕋) * conj (∫ t, fourier k t * f t ∂μ) := by
  rw [← mirror_integral (fun t => fourier k t * mirrorScalar f t),← integral_conj,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [mirror_fourier,mirrorScalar,mirror_involution,map_mul,mul_assoc]

theorem mirror_no_negative
    (hf : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0) :
    ∀ n : ℤ, 0 < n → (∫ t, fourier n t * mirrorScalar f t ∂μ) = 0 := by
  intro n hn
  rw [mirror_moment,hf n hn,map_zero,mul_zero]

theorem mirror_coeff (f : 𝕋 → ℂ) (n : ℕ) :
    fourierCoeff (mirrorScalar f) (n:ℤ) = (-1:ℂ)^n * conj (fourierCoeff f (n:ℤ)) := by
  simp only [fourierCoeff,smul_eq_mul]
  rw [mirror_moment]
  have h : fourier (-(n:ℤ)) ((1/2:ℝ):𝕋) = (-1:ℂ)^n := by
    rw [fourier_neg,← mul_one (n:ℤ),disk_fourier_pow,mirror_half,map_pow,map_neg,map_one]
  rw [h]

theorem mirror_diskSeries (f : 𝕋 → ℂ) (z : ℂ) :
    diskSeries (mirrorScalar f) z = conj (diskSeries f (-conj z)) := by
  unfold diskSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [mirror_coeff,map_mul,map_pow,map_neg,starRingEnd_self_apply,neg_eq_neg_one_mul z,mul_pow]
  ring

theorem mirror_analytic (hf : Integrable f μ) :
    AnalyticOnNhd ℂ (fun z => conj (diskSeries f (-conj z))) (Metric.ball 0 1) := by
  simp_rw [← mirror_diskSeries]
  exact diskSeries_analytic (mirror_integrable hf)

theorem mirror_interior_bound (hf : Integrable f μ) (hb : ∀ᵐ t ∂μ, ‖f t‖ ≤ b)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂μ) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖diskSeries (mirrorScalar f) z‖ ≤ b :=
  diskSeries_bound (mirror_integrable hf) (mirror_bound hb) (mirror_no_negative hp) hz

theorem mirror_strip (z : ℂ) :
    Complex.tan ((Real.pi:ℂ) * (-conj z) / 4) =
      -conj (Complex.tan ((Real.pi:ℂ) * z / 4)) := by
  rw [← Complex.tan_conj,map_div₀,map_mul,Complex.conj_ofReal,mul_neg,neg_div,Complex.tan_neg]
  have e : conj (4:ℂ) = 4 := by
    exact_mod_cast Complex.conj_ofReal 4
  rw [e]

theorem mirror_vertical (u : ℝ) :
    Complex.tan ((Real.pi:ℂ) * (-1 + Complex.I * u) / 4) =
      -conj (Complex.tan ((Real.pi:ℂ) * (1 + Complex.I * u) / 4)) := by
  have e : -1 + Complex.I * u = -conj (1 + Complex.I * u) := by
    rw [map_add,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [e,mirror_strip]

theorem mirror_vertical_point (u : ℝ) (t : 𝕋)
    (h : fourier 1 t = Complex.tan ((Real.pi:ℂ) * (1 + Complex.I * u) / 4)) :
    fourier 1 (mirrorPoint t) = Complex.tan ((Real.pi:ℂ) * (-1 + Complex.I * u) / 4) := by
  rw [mirror_character,h,mirror_vertical]

end LieMemory
