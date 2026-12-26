import ScaleMargin

noncomputable section
namespace GroupScales
open Real

variable {N d ε β C k b c : ℝ}

theorem scale_exp_bound (hn : 1 ≤ N) (hc : 0 < c) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart c ε β C k b * log (N+1) ≤ d) :
    C * (N+1)^k * exp (-β*d) ≤ gapFactor c / (N+1) * (N+1)^(-b) := by
  let L := (C+1)/gapFactor c
  have m := (gap_factor_bounds hc).1
  have hL : 0 < L := div_pos (by positivity) m
  have n : 0 < N+1 := by linarith
  have h : (k+b+1)*log (N+1) + log L ≤ β*d := scale_log_bound hn hc hb hC hd
  have e : (N+1)^k * exp (-β*d) ≤ (N+1)^(-b) / (N+1) / L := by
    calc
      _ ≤ exp (log (N+1)*(-b) - log (N+1) - log L) := by
        rw [Real.rpow_def_of_pos n,← Real.exp_add,Real.exp_le_exp]
        linarith only [h]
      _ = _ := by
        rw [Real.exp_sub,Real.exp_sub,Real.exp_log hL,Real.exp_log n,Real.rpow_def_of_pos n]
  calc
    _ ≤ (C+1) * ((N+1)^(-b) / (N+1) / L) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) e (by positivity) (by positivity)
    _ = _ := by
      unfold L
      rw [div_div_eq_mul_div]
      have c0 : 0 < C+1 := by positivity
      field_simp

theorem scale_absorption (hn : 1 ≤ N) (hc : 0 < c) (he : 0 < ε) (hb : 0 < β)
    (hC : 0 ≤ C) (ha : 0 ≤ b)
    (hd : scaleStart c ε β C k b * log (N+1) ≤ d) :
    C * (N+1)^k * exp (-β*d) ≤ gapFactor c * min 1 (d/N^((1:ℝ)/3)) * (N+1)^(-b) ∧
    C * (N+1)^k * exp (-β*d) ≤ (N+1)^(-b) ∧
    C * (N+1)^k * exp (-β*d) ≤ gapFactor c * min 1 (d/N^((1:ℝ)/3)) := by
  have n : 1 ≤ N+1 := by linarith
  have p : 0 < N+1 := by linarith
  have u : (N+1)^(-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos n (neg_nonpos.mpr ha)
  have h := scale_exp_bound hn hc hb hC hd
  have q := scale_coarse hn hc (scale_initial hn he hd).1
  have w : gapFactor c/(N+1) ≤ 1 := (div_le_one p).mpr ((gap_factor_bounds hc).2.trans n)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right q (by positivity)),
    h.trans (mul_le_of_le_one_left (by positivity) w),
    h.trans ((mul_le_of_le_one_right (div_nonneg (gap_factor_bounds hc).1.le p.le) u).trans q)⟩

end GroupScales
