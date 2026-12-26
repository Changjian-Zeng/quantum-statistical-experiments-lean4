import Tables

noncomputable section
namespace RatioAverage
open Finset Real

variable {D : Type} [Fintype D]

def partition (μ l : D → ℝ) := ∑ i, μ i * exp (l i)

def moment (μ l f : D → ℝ) := ∑ i, μ i * exp (l i) * f i

def tilt (μ l : D → ℝ) (i : D) := μ i * exp (l i) / partition μ l

def mean (μ l f : D → ℝ) := moment μ l f / partition μ l

def covariance (μ l f g : D → ℝ) :=
  mean μ l (fun i => f i * g i) - mean μ l f * mean μ l g

variable {μ : D → ℝ}

theorem partition_pos (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i) (l : D → ℝ) :
    0 < partition μ l := by
  obtain ⟨i,hi,nz⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (exp_pos (l j)).le)
    ⟨i,hi,mul_pos (lt_of_le_of_ne (hw i) (Ne.symm nz)) (exp_pos _)⟩

theorem tilt_nonneg (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i) (l : D → ℝ) (i : D) :
    0 ≤ tilt μ l i :=
  div_nonneg (mul_nonneg (hw i) (exp_pos _).le) (partition_pos hw hp l).le

theorem tilt_total (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i) (l : D → ℝ) :
    ∑ i, tilt μ l i = 1 := by
  unfold tilt
  rw [← sum_div]
  exact div_self (partition_pos hw hp l).ne'

theorem mean_sum (μ l f : D → ℝ) : mean μ l f = ∑ i, tilt μ l i * f i := by
  simp only [mean,moment,tilt,sum_div,div_mul_eq_mul_div]

theorem mean_bounds (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i) (l f : D → ℝ)
    {a b : ℝ} (h : ∀ i, 0 < μ i → a ≤ f i ∧ f i ≤ b) :
    a ≤ mean μ l f ∧ mean μ l f ≤ b := by
  have e (i : D) : tilt μ l i * a ≤ tilt μ l i * f i ∧
      tilt μ l i * f i ≤ tilt μ l i * b := by
    rcases (hw i).eq_or_lt with z|p
    · simp [tilt,← z]
    have n := tilt_nonneg hw hp l i
    exact ⟨mul_le_mul_of_nonneg_left (h i p).1 n,mul_le_mul_of_nonneg_left (h i p).2 n⟩
  rw [mean_sum]
  have low := sum_le_sum (s := univ) fun i _ => (e i).1
  have high := sum_le_sum (s := univ) fun i _ => (e i).2
  rw [← sum_mul,tilt_total hw hp,one_mul] at low
  conv_rhs at high => rw [← sum_mul,tilt_total hw hp,one_mul]
  exact ⟨low,high⟩

end RatioAverage
