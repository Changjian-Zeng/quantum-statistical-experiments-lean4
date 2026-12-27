import Mathlib

namespace NoncommutingTargetRates
open Finset Real
variable {m g : ℕ} {w M ρ : ℝ}

scoped notation "DimSeries" => (fun (m g : ℕ) (w : ℝ) =>
  ∑ j ∈ Finset.range (g + 1), (Nat.choose m j : ℝ) * w^j)

theorem dim_series_nonneg (m g : ℕ) (hw : 0 ≤ w) : 0 ≤ DimSeries m g w :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw _)

theorem dim_series_mono (m g : ℕ) (hw : 0 ≤ w) (h : w ≤ M) :
    DimSeries m g w ≤ DimSeries m g M :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h _) (Nat.cast_nonneg _)

theorem dim_pow {j : ℕ} (hj : (j : ℝ) ≤ m * ρ) (hw : 1 ≤ w)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    w^j ≤ exp (m * ρ * (log w - log q)) * q^j := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have he : (j : ℝ)*(log w - log q) ≤ m * ρ * (log w - log q) :=
    mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr
      ((log_nonpos hq.le hq').trans (log_nonneg hw)))
  apply (Real.log_le_log_iff (pow_pos hw' j)
    (mul_pos (exp_pos _) (pow_pos hq j))).mp
  rw [log_mul (exp_pos _).ne' (pow_pos hq j).ne',log_exp,log_pow,log_pow]
  linarith only [he]

theorem dim_entropy_pos (hw : 1 ≤ w) (hr : 0 < ρ)
    (hr' : ρ ≤ 1/2) (hg : (g:ℝ) ≤ m * ρ) :
    DimSeries m g w ≤ exp (m * (binEntropy ρ + ρ * log w)) := by
  have hρ : 0 < 1 - ρ := by linarith only [hr']
  let q := ρ / (1 - ρ)
  have hq : 0 < q := div_pos hr hρ
  have hu : q ≤ 1 := (div_le_one hρ).mpr (by linarith only [hr'])
  have hm : g ≤ m := by
    have he : (g : ℝ) ≤ m := hg.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith only [hr']))
    exact_mod_cast he
  let c := exp (m * ρ * (log w - log q))
  have hc : 0 ≤ c := (exp_pos _).le
  calc
    _ ≤ ∑ j ∈ range (g+1), c * (q^j * m.choose j) := by
      refine sum_le_sum fun j hj => ?_
      have he : (j : ℝ) ≤ m * ρ := (Nat.cast_le.mpr
        (Nat.le_of_lt_succ (mem_range.mp hj))).trans hg
      rw [← mul_assoc,mul_comm _ (m.choose j : ℝ)]
      exact mul_le_mul_of_nonneg_left (dim_pow he hw hq hu) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range (m+1), c * (q^j * m.choose j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hm _))
        (fun _ _ _ => by positivity)
    _ = c * (q+1)^m := by rw [add_pow,Finset.mul_sum]; simp only [one_pow,mul_one]
    _ = _ := by
      have h1 : q+1 = (1-ρ)⁻¹ := by unfold q; field_simp; ring
      have h2 : log q = log ρ - log (1 - ρ) := log_div hr.ne' hρ.ne'
      rw [← exp_log (show 0 < q+1 by positivity),← exp_nat_mul]
      unfold c
      rw [← exp_add,h1,h2,binEntropy,log_inv,log_inv]
      congr 1
      ring

theorem dim_entropy (hw : 1 ≤ w) (hr : 0 ≤ ρ)
    (hr' : ρ ≤ 1/2) (hg : (g:ℝ) ≤ m * ρ) :
    DimSeries m g w ≤ exp (m * (binEntropy ρ + ρ * log w)) := by
  rcases hr.eq_or_lt with h | h
  · subst ρ
    have he : g = 0 := by simpa using hg
    simp [he]
  exact dim_entropy_pos hw h hr' hg

end NoncommutingTargetRates
