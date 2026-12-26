import QuantumCommon.SourceSize

/-! One integer cutoff for every point with the same upper bound on the rate. -/
namespace QuantumCommon
open Real

variable {n m R : ℕ} {w M S C J ρ e b L : ℝ}

theorem source_window_margin (hn : 0 < n) (hm : m ≤ n) (hr : ρ < 1)
    (he : 0 < e) (hb : 1 ≤ b) (hL : 0 < L)
    (hS : 4*(log (4/(1-ρ)+1) - 2*log e + 1) ≤ S)
    (hs : log n ≤ S/16) (hl : -log L ≤ S/16) :
    log (2*((m:ℝ)+1)/(1-ρ)+√n) - 2*log (e*L*√b) + 1 ≤ S/2 := by
  have hd := sub_pos.mpr hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hh : √n ≤ (n:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), sq]
    exact le_mul_of_one_le_right (by positivity) hn'
  have ha : 2*((m:ℝ)+1)/(1-ρ)+√n ≤ (4/(1-ρ)+1)*n := by
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) hd.le) hh
  have hx := Real.log_le_log (by positivity) ha
  rw [Real.log_mul (by positivity) (by positivity)] at hx
  have hb' := zero_lt_one.trans_le hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hb'.le,
    Real.log_mul he.ne' hL.ne']
  have hpos := Real.log_nonneg hn'
  linarith only [hS,hs,hl,hx,hpos,Real.log_nonneg hb]

theorem source_window_floor (hw : 1 ≤ w) (hM : 16384 ≤ M)
    (hn : M*w^3 ≤ n) (hm : m ≤ n) (hc : 32*C ≤ w)
    (hr : ρ < 1) (he : 0 < e) (hb : 1 ≤ b) (hR : 2*(R:ℝ) ≤ M)
    (hk : 4*(log (4/(1-ρ)+1) - 2*log e + 1) ≤ M) :
    let s := (n:ℝ)/w^2
    let N := ⌊s/2⌋₊
    R ≤ N ∧ (N:ℝ) ≤ s/2 ∧ √n * exp (-s/2) ≤ 1 ∧
    ∀ J ≤ C/w^3, ∀ L ≥ (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J),
      2*((m:ℝ)+1)*exp (-(N:ℝ))/(1-ρ) + √n*exp (-s) ≤ (e*L*√b)^2 := by
  intro s N
  obtain ⟨hn',h₁,h₂⟩ := source_window_size hw hM hn
  have hs : 0 ≤ s := by unfold s; positivity
  have hx := source_window_log hn' (hM.trans h₁) h₂
  have hy : (R:ℝ) ≤ s/2 := by unfold s; linarith only [hR,h₁]
  refine ⟨Nat.le_floor hy, Nat.floor_le (by positivity), source_window_error hn' hs hx, ?_⟩
  intro J hj L hL
  have hw' := zero_lt_one.trans_le hw
  have hpos : 0 < (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) := by positivity
  have hv := source_window_margin hn' hm hr he hb hpos (hk.trans h₁) hx
    (source_rate_log hn' hw hc hj hx)
  exact (source_common_floor hr he hpos hb hy hv).2.2 L hL

end QuantumCommon
