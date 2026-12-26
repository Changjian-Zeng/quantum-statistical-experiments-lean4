import QuantumCommon.BandCost

/-! Uniform normalization of the slice and terminal bounds over a common threshold range. -/
namespace QuantumCommon
open Real

variable {n m : ℕ} {p ρ C b D G T S ε t N E : ℝ}

private theorem source_size (hm : n ≤ 2*m) :
    Real.sqrt n / Real.sqrt m ≤ 2 := by
  by_cases hz : m = 0
  · simp [hz]
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt m)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem source_ratio {A : ℝ} (hr : p/(1-p) ≤ ρ) (hr' : ρ < 1)
    (hm : n ≤ 2*m) (hA : 0 ≤ A) (hg : G ≤ A) :
    Real.sqrt n / Real.sqrt m * (G / (1-p/(1-p))) ≤ 2*A/(1-ρ) := by
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hg (by positivity)).trans
      (mul_le_mul_of_nonneg_right (source_size hm) hA))
    (sub_pos.mpr hr') (sub_le_sub_left hr 1)

theorem source_error (n : ℕ) (he : ε ≤ Real.exp (-T)) (ht : t ≤ T-S) :
    Real.sqrt n * Real.exp t * ε ≤ Real.sqrt n * Real.exp (-S) := by
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ Real.sqrt n * Real.exp t)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)

theorem source_pay_scale (hr : p/(1-p) ≤ ρ) (hr' : ρ < 1)
    (hm : n ≤ 2*m) (hb : 1 ≤ b) (hC : 0 ≤ C) (hg : G ≤ C*b)
    (he : ε ≤ Real.exp (-T)) (ht : t ≤ T-S) (hN : N ≤ S/2)
    (hs : Real.sqrt n * Real.exp (-S/2) ≤ 1)
    (hD : Real.exp 1 * (2*C/(1-ρ)+1) ≤ D^2) :
    bandScale n m p t ε G N ≤ (D*Real.sqrt b)^2 := by
  have hb' := zero_le_one.trans hb
  have ha := source_ratio hr hr' hm (mul_nonneg hC hb') hg
  have hx := source_error n he (show t+N ≤ T-S/2 by linarith)
  rw [neg_div] at hs
  rw [bandScale, mul_pow, Real.sq_sqrt hb']
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add ha (hx.trans (hs.trans hb))) (Real.exp_pos 1).le) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hD hb')

theorem source_cost_bound {A : ℝ} (hr : p/(1-p) ≤ ρ) (hr' : ρ < 1)
    (hm : n ≤ 2*m) (hA : 0 ≤ A) (hg : G ≤ A)
    (he : ε ≤ Real.exp (-T)) (ht : t ≤ T-S) (N : ℝ) :
    bandCost n m p t ε G N ≤ 2*A*Real.exp (-N)/(1-ρ) + Real.sqrt n*Real.exp (-S) := by
  rw [bandCost, mul_assoc 2 A]
  exact add_le_add (source_ratio hr hr' hm (by positivity)
    (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le)) (source_error n he ht)

theorem source_pay_cost (hr : p/(1-p) ≤ ρ) (hr' : ρ < 1) (hm : n ≤ 2*m)
    (hg : G ≤ (m:ℝ)+1) (he : ε ≤ Real.exp (-T)) (ht : t ≤ T-S)
    (hE : 2*((m:ℝ)+1)*Real.exp (-N)/(1-ρ) + Real.sqrt n*Real.exp (-S) ≤ E^2) :
    bandCost n m p t ε G N ≤ E^2 :=
  (source_cost_bound hr hr' hm (by positivity) hg he ht N).trans hE

theorem source_pay_card (hr : p/(1-p) ≤ ρ) (hr' : ρ < 1) (hm : n ≤ 2*m)
    (he : ε ≤ Real.exp (-T)) (ht : t ≤ T-S)
    (hE : 2*((m:ℝ)+1)*Real.exp (-N)/(1-ρ) + Real.sqrt n*Real.exp (-S) ≤ E^2) :
    bandCost n m p t ε (Fintype.card (Fin (m/2+1))) N ≤ E^2 := by
  refine source_pay_cost hr hr' hm ?_ he ht hE
  rw [Fintype.card_fin]
  exact_mod_cast (show m/2+1 ≤ m+1 by omega)

end QuantumCommon
