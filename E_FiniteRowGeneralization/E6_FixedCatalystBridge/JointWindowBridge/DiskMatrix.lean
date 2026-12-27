import CompleteReturn
import DiskSeries
import CircleConvolution

noncomputable section
namespace LieMemory
open AddCircle MeasureTheory
open scoped Matrix.Norms.L2Operator

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "μ" => (@haarAddCircle 1 inferInstance)

variable {d : ℕ} {G H : 𝕋 → Space d} {A B : ℝ}

def diskMatrix (G : 𝕋 → Space d) (z : ℂ) : Space d :=
  Matrix.of fun i j => diskSeries (fun t => G t i j) z

theorem diskMatrix_analytic (ig : ∀ i j, Integrable (fun t => G t i j) μ) :
    AnalyticOnNhd ℂ (diskMatrix G) (Metric.ball 0 1) := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  let g := fun z : ℂ => fun i j => diskSeries (fun t => G t i j) z
  have h : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    AnalyticOnNhd.pi (f := fun i z j => diskSeries (fun t => G t i j) z)
      (fun i => AnalyticOnNhd.pi (f := fun j => diskSeries (fun t => G t i j))
        (fun j => diskSeries_analytic (ig i j)))
  intro z hz
  exact (M.analyticAt (g z)).comp (h z hz)

theorem diskMatrix_bound (ig : ∀ i j, Integrable (fun t => G t i j) μ)
    (bg : ∀ i j, ∀ᵐ t ∂μ, ‖G t i j‖ ≤ A)
    (ng : ∀ i j (n : ℤ), 0 < n → (∫ t, fourier n t * G t i j ∂μ) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ i j, ‖diskMatrix G z i j‖ ≤ A :=
  fun i j => diskSeries_bound (ig i j) (bg i j) (ng i j) hz

theorem diskSeries_constant (c z : ℂ) : diskSeries (fun _ => c) z = c := by
  unfold diskSeries
  rw [tsum_eq_single 0]
  · simp [fourierCoeff_const]
  · intro n hn
    simp [fourierCoeff_const,hn]

theorem diskMatrix_mul
    (ig : ∀ i j, Integrable (fun t => G t i j) μ)
    (ih : ∀ i j, Integrable (fun t => H t i j) μ)
    (bg : ∀ i j, ∀ᵐ t ∂μ, ‖G t i j‖ ≤ A)
    (bh : ∀ i j, ∀ᵐ t ∂μ, ‖H t i j‖ ≤ B)
    (ng : ∀ i j (n : ℤ), 0 < n → (∫ t, fourier n t * G t i j ∂μ) = 0)
    (nh : ∀ i j (n : ℤ), 0 < n → (∫ t, fourier n t * H t i j ∂μ) = 0)
    (eq : ∀ᵐ t ∂μ, G t * H t = 1) :
    ∀ z : ℂ, ‖z‖ < 1 → diskMatrix G z * diskMatrix H z = 1 := by
  intro z hz
  ext i j
  let a (k : Fin d) (t : 𝕋) := G t i k * H t k j
  have p (k : Fin d) := conv_product (ig i k) (ih k j) (bg i k) (bh k j) (ng i k) (nh k j)
  let K (t : 𝕋) := (1 - fourier (-1) t * z)⁻¹
  let c := (1 : Space d) i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, ∫ t, K t * a k t ∂μ := by
      apply Finset.sum_congr rfl
      intro k _
      have h : diskSeries (a k) z = diskMatrix G z i k * diskMatrix H z k j :=
        (p k).2.2.2 z hz
      exact h.symm.trans (diskSeries_cauchy (p k).1 hz)
    _ = ∫ t, ∑ k, K t * a k t ∂μ := by
      exact (integral_finsetSum Finset.univ (f := fun k t => K t * a k t)
        (fun k _ => disk_cauchy_integrable (p k).1 hz (-1))).symm
    _ = ∫ t, K t * c ∂μ := by
      apply integral_congr_ae
      filter_upwards [eq] with t ht
      rw [← Finset.mul_sum]
      exact congrArg (K t * ·) (congrArg (fun m : Space d => m i j) ht)
    _ = c := (diskSeries_cauchy (f := fun _ => c) (integrable_const _) hz).symm.trans
      (diskSeries_constant c z)

end LieMemory
