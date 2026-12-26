import TiltMoments

noncomputable section
namespace RatioAverage
open Finset Real

variable {D : Type} [Fintype D] {t : ℝ} {μ f g h : D → ℝ} {l v : D → ℝ → ℝ}

theorem partition_deriv (μ : D → ℝ) (hl : ∀ i, HasDerivAt (l i) (g i) t) :
    HasDerivAt (fun s => partition μ (fun i => l i s))
      (moment μ (fun i => l i t) g) t := by
  unfold partition moment
  refine HasDerivAt.fun_sum (A := fun i s => μ i * exp (l i s)) (fun i _ => ?_)
  simpa only [mul_assoc] using (hl i).exp.const_mul (μ i)

theorem moment_deriv (μ : D → ℝ) (hl : ∀ i, HasDerivAt (l i) (g i) t)
    (hv : ∀ i, HasDerivAt (v i) (h i) t) :
    HasDerivAt (fun s => moment μ (fun i => l i s) (fun i => v i s))
      (moment μ (fun i => l i t) (fun i => v i t * g i) + moment μ (fun i => l i t) h) t := by
  unfold moment
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun i s => μ i * exp (l i s) * v i s) (fun i _ => ?_)
  have r := ((hl i).exp.const_mul (μ i)).fun_mul (hv i)
  rw [show μ i * exp (l i t) * (v i t * g i) =
    μ i * (exp (l i t) * g i) * v i t by ring]
  exact r

theorem inverse_deriv (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hl : ∀ i, HasDerivAt (l i) (g i) t) :
    HasDerivAt (fun s => (partition μ (fun i => l i s))⁻¹)
      ((partition μ (fun i => l i t))⁻¹ * -mean μ (fun i => l i t) g) t := by
  have z := (partition_pos hw hp (fun i => l i t)).ne'
  have e := (partition_deriv μ hl).fun_inv z
  have eq : (partition μ (fun i => l i t))⁻¹ * -mean μ (fun i => l i t) g =
      -moment μ (fun i => l i t) g / (partition μ (fun i => l i t))^2 := by
    unfold mean
    field_simp
  rw [eq]
  exact e

theorem mean_deriv (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hl : ∀ i, HasDerivAt (l i) (g i) t) (hv : ∀ i, HasDerivAt (v i) (h i) t) :
    HasDerivAt (fun s => mean μ (fun i => l i s) (fun i => v i s))
      (covariance μ (fun i => l i t) (fun i => v i t) g + mean μ (fun i => l i t) h) t := by
  have z := (partition_pos hw hp (fun i => l i t)).ne'
  have e := (moment_deriv μ hl hv).fun_div (partition_deriv μ hl) z
  unfold covariance mean
  convert e using 1
  field_simp
  ring

end RatioAverage
