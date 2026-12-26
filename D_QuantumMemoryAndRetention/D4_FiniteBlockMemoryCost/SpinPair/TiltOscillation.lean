import TiltMoments

noncomputable section
namespace RatioAverage
open Finset Real

variable {D : Type} [Fintype D]

theorem pair_identity {p : D → ℝ} (ht : ∑ i, p i = 1) (f g : D → ℝ) :
    ∑ i, ∑ j, (p i * p j) * ((f i - f j) * (g i - g j)) =
      2 * ((∑ i, p i * (f i * g i)) - (∑ i, p i * f i) * (∑ i, p i * g i)) := by
  have row (i : D) : ∑ j, p i * p j * ((f i-f j) * (g i-g j)) =
      p i * (f i*g i) - p i*f i * (∑ j, p j*g j) - p i*g i * (∑ j, p j*f j) +
        p i * (∑ j, p j * (f j*g j)) := by
    calc
      _ = ∑ j, (p j * (p i * (f i*g i)) - p i*f i * (p j*g j) -
            p i*g i * (p j*f j) + p i * (p j * (f j*g j))) := by
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
        ← sum_mul,ht,one_mul,← mul_sum,← mul_sum,← mul_sum]
  simp_rw [row]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← sum_mul (f := fun i => p i * f i),← sum_mul (f := fun i => p i * g i),
    ← sum_mul (f := p),ht]
  ring

theorem covariance_pair {μ : D → ℝ} (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f g : D → ℝ) :
    2 * covariance μ l f g =
      ∑ i, ∑ j, (tilt μ l i * tilt μ l j) * ((f i - f j) * (g i - g j)) := by
  simp only [covariance,mean_sum]
  exact (pair_identity (tilt_total hw hp l) f g).symm

theorem covariance_bound {μ : D → ℝ} (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f g : D → ℝ) {u v : ℝ}
    (hf : ∀ i j, 0 < μ i → 0 < μ j → |f i-f j| ≤ u)
    (hg : ∀ i j, 0 < μ i → 0 < μ j → |g i-g j| ≤ v) :
    |covariance μ l f g| ≤ u * v / 2 := by
  let p := tilt μ l
  have ht : ∑ i, p i = 1 := tilt_total hw hp l
  have term (i j : D) :
      |p i * p j * ((f i - f j) * (g i - g j))| ≤ p i * p j * (u*v) := by
    rcases (hw i).eq_or_lt with ei|hi
    · simp [p,tilt,← ei]
    rcases (hw j).eq_or_lt with ej|hj
    · simp [p,tilt,← ej]
    have w : 0 ≤ p i * p j := mul_nonneg (tilt_nonneg hw hp l i) (tilt_nonneg hw hp l j)
    rw [abs_mul,abs_of_nonneg w,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf i j hi hj) (hg i j hi hj)
      (abs_nonneg _) ((abs_nonneg _).trans (hf i j hi hj))) w
  have bound : |2 * covariance μ l f g| ≤ u*v := by
    rw [covariance_pair hw hp]
    calc
      _ ≤ ∑ i, |∑ j, p i * p j * ((f i - f j) * (g i - g j))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, p i * p j * (u*v) :=
        sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => term i j)
      _ = _ := by simp only [← sum_mul,← mul_sum,ht,mul_one,one_mul]
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at bound
  linarith only [bound]

end RatioAverage
