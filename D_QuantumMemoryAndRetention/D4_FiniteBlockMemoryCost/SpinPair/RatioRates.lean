import RatioAverage

noncomputable section
namespace RatioBounds
open Finset Real RatioAverage

variable {D : Type} [Fintype D] {μ : D → ℝ} {a b s u : ℝ}

theorem negative_mean_lower (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f : D → ℝ) (hf : ∀ i, 0 < μ i → s ≤ -f i) : s ≤ -mean μ l f := by
  have e (i : D) : tilt μ l i * s ≤ tilt μ l i * -f i := by
    rcases (hw i).eq_or_lt with z|p
    · simp [tilt,← z]
    exact mul_le_mul_of_nonneg_left (hf i p) (tilt_nonneg hw hp l i)
  have t := sum_le_sum (s := univ) fun i _ => e i
  rw [← sum_mul,tilt_total hw hp,one_mul] at t
  simp only [mul_neg,sum_neg_distrib] at t
  rwa [mean_sum]

theorem negative_mean_bounds (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f : D → ℝ) (hf : ∀ i, 0 < μ i → a ≤ -f i ∧ -f i ≤ b) :
    a ≤ -mean μ l f ∧ -mean μ l f ≤ b := by
  have p : -b ≤ mean μ l f ∧ mean μ l f ≤ -a := by
    apply mean_bounds hw hp
    intro i hi
    obtain ⟨v,w⟩ := hf i hi
    constructor <;> linarith
  constructor <;> linarith

theorem bounded_covariance (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f g : D → ℝ) (hu : u ≤ a)
    (df : ∀ i j, 0 < μ i → 0 < μ j → |f i - f j| ≤ u)
    (dg : ∀ i j, 0 < μ i → 0 < μ j → |g i - g j| ≤ u) :
    covariance μ l f g ≤ a^2/2 := by
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  have hi := lt_of_le_of_ne (hw i) (Ne.symm nz)
  have h0 := (abs_nonneg _).trans (df i i hi hi)
  refine (le_abs_self _).trans ((covariance_bound hw hp l f g df dg).trans ?_)
  rw [sq]
  exact div_le_div_of_nonneg_right (mul_le_mul hu hu h0 (h0.trans hu)) (by norm_num)

theorem rate_lower (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (l f g h : D → ℝ) (ha : 0 ≤ a) (hu : u ≤ a)
    (hf : ∀ i, 0 < μ i → a ≤ -f i) (hg : ∀ i, 0 < μ i → a ≤ -g i)
    (hh : ∀ i, 0 < μ i → s ≤ -h i)
    (df : ∀ i j, 0 < μ i → 0 < μ j → |f i - f j| ≤ u)
    (dg : ∀ i j, 0 < μ i → 0 < μ j → |g i - g j| ≤ u) :
    a^2/2+s ≤ mean μ l f * mean μ l g - covariance μ l f g - mean μ l h := by
  have p := negative_mean_lower hw hp l f hf
  have q := negative_mean_lower hw hp l g hg
  have r := negative_mean_lower hw hp l h hh
  have w := bounded_covariance hw hp l f g hu df dg
  have e := mul_le_mul p q ha (ha.trans p)
  linarith only [e,r,w]

theorem ratio_upper (hw : ∀ i, 0 ≤ μ i) (ht : ∑ i, μ i = 1)
    {L : D → ℝ → ℝ → ℝ} {x y k : ℝ} (hl : ∀ i, 0 < μ i → k ≤ L i x y) :
    ratio μ L x y ≤ exp (-k) := by
  have e : exp k ≤ partition μ (slice L x y) := by
    calc
      _ = ∑ i, μ i * exp k := by rw [← sum_mul,ht,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rcases (hw i).eq_or_lt with z|p
        · rw [← z,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hl i p)) p.le
  rw [ratio,exp_neg]
  exact inv_anti₀ (exp_pos _) e

end RatioBounds
